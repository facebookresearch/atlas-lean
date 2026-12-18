/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqAvoidGFNinePatterns
import MathlibExt.Combinatorics.Enumerative.MotzkinTriangle

/-!
# Tests for inversion sequences avoiding nine patterns

The generating-function identity holds for the canonical square root of `1 - 2x - 3x²`.
Concrete inversion sequences show the shape of the avoiders: the entries before the last one
increase weakly and no value occurs three times, while the last entry only has to exceed the
entry two places before it.

## References

* Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
  (2024), Article A76, Theorem 22.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqAvoidGFNinePatterns

open MetaMathlibExt PowerSeries

example :
    2 * X ^ 2 * (1 + X) *
        invSeqAvoidGF ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0],
          ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]} : Set (Fin 3 → ℕ)) =
      2 - 3 * X - 3 * X ^ 2 + (X - 2) * motzkinSquareRoot := by
  refine invSeqAvoidGF_nine_patterns _ motzkinSquareRoot_isSquareRoot.2 ?_
  rw [pow_two, motzkinSquareRoot_isSquareRoot.1, motzkinDiscriminant, map_one]
  rfl

/-- An avoider whose last entry lies below the entry before it. -/
private def descentAtEnd : Fin 5 → ℕ := ![0, 0, 1, 3, 2]

example : (∀ i, descentAtEnd i ≤ i) ∧
    ∀ p ∈ ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0],
      ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]} : Set (Fin 3 → ℕ)),
      ¬ InvSeqContainsPattern descentAtEnd p := by
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton,
    invSeqContainsPattern_iff_exists_indices, InvSeqPatternSameOrder]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- A last entry equal to the entry two places before it gives the pattern $010$. -/
private def repeatAtEnd : Fin 5 → ℕ := ![0, 1, 1, 2, 1]

example : (∀ i, repeatAtEnd i ≤ i) ∧ InvSeqContainsPattern repeatAtEnd ![0, 1, 0] := by
  simp only [invSeqContainsPattern_iff_exists_indices, InvSeqPatternSameOrder]
  decide

end MathlibExtTest.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqAvoidGFNinePatterns
