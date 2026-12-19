/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.Congruences.HopcroftTotalWork

/-!
# Client tests for Hopcroft's total-work bound

The fixtures cover a one-state DFA with no pops and a two-letter DFA whose
nonempty trace charges repeated predecessors and a pop with no predecessors.
-/

namespace DFA.Hopcroft.TotalWorkTests

private def oneStateDFA : DFA Unit Unit where
  step _ _ := ()
  start := ()
  accept := Set.univ

private instance : DecidablePred (· ∈ oneStateDFA.accept) :=
  fun q => inferInstanceAs (Decidable (q ∈ (Set.univ : Set Unit)))

/-- A one-state accepting DFA starts with no splitters and charges no work. -/
example :
    hopcroftSplitters oneStateDFA 2 (initP oneStateDFA) (initW oneStateDFA) = [] ∧
    hopcroftCost oneStateDFA
      (hopcroftSplitters oneStateDFA 2 (initP oneStateDFA) (initW oneStateDFA)) = 0 := by
  decide

private def twoLetterDFA : DFA (Fin 2) (Fin 3) where
  step _ a := if a = 0 then 0 else 1
  start := 0
  accept := {0}

private instance : DecidablePred (· ∈ twoLetterDFA.accept) :=
  fun q => inferInstanceAs (Decidable (q ∈ ({0} : Set (Fin 3))))

/-- The first pop charges all three predecessors of `0`; the second has no predecessors
and still charges one unit for its pop. Charging splitter sizes would give `4`, not `5`. -/
example :
    hopcroftSplitters twoLetterDFA 8 (initP twoLetterDFA) (initW twoLetterDFA) =
      [({0}, 0), ({0}, 1)] ∧
    hopcroftCost twoLetterDFA
      (hopcroftSplitters twoLetterDFA 8 (initP twoLetterDFA) (initW twoLetterDFA)) = 5 := by
  decide

/-- The same constant from the public theorem applies to both concrete traces. -/
example : ∃ C : ℕ,
    hopcroftCost oneStateDFA
      (hopcroftSplitters oneStateDFA 2 (initP oneStateDFA) (initW oneStateDFA)) ≤
        C * 1 * 2 * (Nat.log 2 2 + 1) ∧
    hopcroftCost twoLetterDFA
      (hopcroftSplitters twoLetterDFA 8 (initP twoLetterDFA) (initW twoLetterDFA)) ≤
        C * 2 * 4 * (Nat.log 2 4 + 1) := by
  obtain ⟨C, hC⟩ := Cslib.HopcroftCostWanted.hopcroft_total_work
  exact ⟨C, hC Unit Unit oneStateDFA, hC (Fin 2) (Fin 3) twoLetterDFA⟩

end DFA.Hopcroft.TotalWorkTests
