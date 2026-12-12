"""Linux measurement for a single fresh native child, including process startup."""
import json, resource, subprocess, sys, time
t = time.monotonic()
result = subprocess.run(sys.argv[1:],timeout=1800)
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
print(json.dumps(dict(seconds=time.monotonic()-t, maxrss_KiB=usage.ru_maxrss,
                      cpu=usage.ru_utime+usage.ru_stime, exit=result.returncode)),file=sys.stderr)
sys.exit(result.returncode)
