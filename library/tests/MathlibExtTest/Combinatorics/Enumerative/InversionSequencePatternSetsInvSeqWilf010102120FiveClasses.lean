/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf010102120FiveClasses
import Mathlib.Tactic.FinCases

/-!
# Tests for the five-pattern I-Wilf equivalences

Specialize all four counting-function equalities at lengths seven and eight, derive the
endpoint equivalence, and exhibit a bounded sequence that separates the first two avoidance
sets.

## References

* Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24 (2024),
  Article A76, Theorem 9 (`integers-2024-A76-thm-9`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf010102120FiveClasses

open MetaMathlibExt

private def family (p q : Fin 3 → ℕ) : Set (Fin 3 → ℕ) :=
  {![0, 1, 0], p, ![1, 0, 2], ![1, 2, 0], q}

example : invSeqAvoidCount (family ![1, 0, 0] ![2, 0, 1]) 7 =
    invSeqAvoidCount (family ![1, 1, 0] ![2, 0, 1]) 7 :=
  congrFun invSeq_wilf_010_102_120_five_classes.1 7

example : invSeqAvoidCount (family ![1, 0, 0] ![2, 1, 0]) 7 =
    invSeqAvoidCount (family ![1, 0, 1] ![2, 1, 0]) 7 :=
  congrFun invSeq_wilf_010_102_120_five_classes.2.1 7

example : invSeqAvoidCount (family ![1, 0, 1] ![2, 1, 0]) 8 =
    invSeqAvoidCount (family ![1, 1, 0] ![2, 1, 0]) 8 :=
  congrFun invSeq_wilf_010_102_120_five_classes.2.2.1 8

example : invSeqAvoidCount (family ![1, 1, 0] ![2, 1, 0]) 8 =
    invSeqAvoidCount (family ![1, 0, 1] ![2, 0, 1]) 8 :=
  congrFun invSeq_wilf_010_102_120_five_classes.2.2.2 8

example : invSeqAvoidCount (family ![1, 0, 0] ![2, 1, 0]) =
    invSeqAvoidCount (family ![1, 0, 1] ![2, 0, 1]) :=
  invSeq_wilf_010_102_120_five_classes.2.1.trans
    (invSeq_wilf_010_102_120_five_classes.2.2.1.trans
      invSeq_wilf_010_102_120_five_classes.2.2.2)

private def witness : Fin 5 → ℕ := ![0, 0, 2, 2, 1]

example : (∀ i, witness i ≤ i) ∧
    (∀ p ∈ family ![1, 0, 0] ![2, 0, 1], ¬ InvSeqContainsPattern witness p) ∧
    InvSeqContainsPattern witness ![1, 1, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro p hp
    simp only [family, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals rw [invSeqContainsPattern_iff_exists_indices]
    all_goals simp [witness, invSeqPatternSameOrder_iff, Fin.exists_fin_succ]
  · apply (invSeqContainsPattern_iff_exists_indices witness _).mpr
    exact ⟨2, 3, 4, by decide, by decide,
      by simp [witness, invSeqPatternSameOrder_iff]⟩

end MathlibExtTest.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf010102120FiveClasses
