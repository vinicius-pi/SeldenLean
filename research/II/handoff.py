"""Local supervised rehearsal. Run with the DeepLodge venv and sibling checkouts."""
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

repo = Path(__file__).resolve().parents[2]
mason = repo.parent / "deep-mason"
lodge = repo.parent / "DeepLodge"
dest = Path(sys.argv[1]).resolve()
if any(dest.is_relative_to(r) for r in (repo, mason, lodge)):
    raise ValueError("Use a new directory outside the source checkouts")
dest.mkdir(parents=True, exist_ok=False)
os.environ["MASON_HOME"] = str(dest / "runtime")
sys.path[:0] = [str(mason), str(lodge)]
from src import supervised_factory as factory
from src.native_tools import git_environment
from deeplodge.kernel.gatekeeper import ConstitutionalGatekeeper, GatekeeperRequest, TestExecutionClaim
from deeplodge.kernel.formal_receipt import compute_tree_sha256


def require(test, msg):
    if not test:
        raise RuntimeError(msg)


def output(cwd, *cmd):
    return subprocess.check_output(cmd, cwd=cwd, env=git_environment(), text=True,
                                   timeout=60).strip()


lake = Path(output(repo, "lean", "--print-prefix")) / "bin/lake"
require(lake.is_file(), "pinned Lake missing")
command = shlex.join([str(lake), "env", "lean", "Candidate.lean"])
baseline = (repo / "research/II/Language.lean").read_bytes()
bad = baseline + b"\ntheorem impossible : (0 : Nat) = 1 := by decide\n"


def exercise(label, candidate, expected):
    root = dest / label
    source, stage = root / "source", root / "stage"
    source.mkdir(parents=True)
    (source / "lakefile.toml").write_text(
        'name = "Rehearsal"\n[[require]]\nname = "PrecedentLean"\npath = '
        + json.dumps(str(repo)) + '\n')
    (source / ".gitignore").write_text(".lake/\n")
    shutil.copyfile(repo / "lean-toolchain", source / "lean-toolchain")
    output(source, str(lake), "update")
    output(source, "git", "init", "-q")
    output(source, "git", "add", ".gitignore", "lean-toolchain", "lakefile.toml", "lake-manifest.json")
    output(source, "git", "-c", "user.name=Cloud Fixture", "-c",
           "user.email=fixture@example.invalid", "commit", "-qm", "Pinned local fixture")
    shutil.copytree(source, stage)
    gate = ConstitutionalGatekeeper(allowed_roots=[str(stage)])
    allowed = gate.enforce(GatekeeperRequest(action_type="command", command=command))
    require(allowed.approved and allowed.approval_scope == "POLICY_ONLY", allowed.to_json())
    require(not gate.enforce(GatekeeperRequest(action_type="command",
            command="git push --force")).approved, "forbidden command admitted")
    require(not gate.scope_limiter.validate_path(str(source / "Candidate.lean"), "write").allowed,
            "source write admitted")
    path = stage / "Candidate.lean"
    require(gate.scope_limiter.validate_path(str(path), "write").allowed, "bad stage")
    store = factory.FactoryStore(root / "state")
    task = "selden-" + label
    factory.seed(store, {"id": task, "project": "selden-language", "reserved_work_units": 10,
        "frontiers": [{"id": "proof", "goal": "Check policy certificate locally",
        "work_kind": "experiment", "scope": ["Candidate.lean"],
        "allowed_paths": ["Candidate.lean"], "max_seconds": 60,
        "verification_commands": [command]}]})
    factory.select(store, task)
    factory.bind(store, task, "proof", source, stage)
    path.write_bytes(candidate)
    digest = compute_tree_sha256(stage, [path.name])
    packet = None
    try:
        packet = factory.verify(store, task, "proof", source, root / "bundle")
    except factory.FactoryError:
        if expected:
            raise
    status = store.get(task + ".proof")["status"]
    require(status == ("WAITING_REVIEW" if expected else "BLOCKED_LOCAL_STATE"), status)
    result, = json.loads((root / "bundle/manifest.json").read_text())["commands"]
    require(result["command"] == command and not result["timed_out"], "wrong execution")
    require(result["returncode"] == (0 if expected else 1), "unexpected exit")
    text = result["stdout"] + result["stderr"]
    require("PrecedentLean.Language.structural" in text, "structural theorem missing")
    if not expected:
        require("decide" in text and "error:" in text, "unexpected failure")
        recovery = factory.recover(store, task)
        require(recovery and recovery[0]["automatic_retry"] is False, "retry enabled")
    else:
        require(packet["claim_scope"] == "LOCAL_VERIFICATION_COMMANDS_ONLY", "scope")
    audit = gate.enforce(GatekeeperRequest(action_type="test_audit",
        test_claim=TestExecutionClaim(test_suite_name="Lean", raw_output=text,
                                      exit_code=result["returncode"])))
    require(not audit.approved and not audit.execution_authenticated, "stdout promoted")
    require(compute_tree_sha256(stage, [path.name]) == digest, "candidate changed")
    require(not output(source, "git", "status", "--porcelain"), "source changed")
    # Check stale evidence on a separate copy, preserving the review bundle.
    stale = root / "drift"
    stale.mkdir()
    (stale / path.name).write_bytes(candidate + b"\n")
    require(compute_tree_sha256(stale, [path.name]) != digest, "stale digest accepted")
    return dict(case=label, status=status, exit=result["returncode"], tree=digest,
                policy=allowed.approval_scope, stdout_rejected=audit.failing_stage,
                source_clean=True, candidate_sha256=hashlib.sha256(candidate).hexdigest())


report = {"revisions": {p.name: output(p, "git", "rev-parse", "HEAD")
                        for p in (repo, mason, lodge)}, "scope": "local commands only",
          "cases": [exercise("valid", baseline, True), exercise("invalid", bad, False)]}
(dest / "handoff.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
