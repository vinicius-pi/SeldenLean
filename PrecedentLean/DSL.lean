import PrecedentLean.ReasonModel

namespace PrecedentLean

/-- Custom tactic to discharge finite precedential consistency and bindingness goals. -/
macro "stare_decisis" : tactic =>
  `(tactic| (
      try simp only [Permissible, Consistent, Required,
                     inconsistent_iff_pairwise_conflict,
                     PairwiseConflict, SubFactors, Scenario.forSide]
      decide))

/-- Ergonomic syntax for declaring verified precedent records. -/
syntax "precedent " str
       " facts: " term
       " ratio: " term
       " held: "  term : term

macro_rules
  | `(precedent $n facts: $fs ratio: $rs held: $s) =>
    `({ name           := $n
        facts          := $fs
        ratio          := $rs
        outcome        := $s
        ratio_nonempty := by decide
        ratio_in_facts := by decide
        ratio_polarity := by decide : Case _ })

end PrecedentLean
