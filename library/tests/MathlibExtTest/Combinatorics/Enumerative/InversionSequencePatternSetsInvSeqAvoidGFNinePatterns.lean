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
# Tests for inversion sequences avoiding nine or eight patterns

The generating-function identities hold for the canonical square root of `1 - 2x - 3x²`.
For the nine-pattern set the entries before the last one increase weakly and no value occurs
three times, while the last entry only has to exceed the entry two places before it. Allowing
`110` gives additional avoiders with a repeated high entry in the final descent.

## References

* Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
  (2024), Article A76, Theorem 22.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqAvoidGFNinePatterns

open MetaMathlibExt PowerSeries

private theorem square : motzkinSquareRoot ^ 2 = 1 - 2 * X - 3 * X ^ 2 := by
  rw [pow_two, motzkinSquareRoot_isSquareRoot.1, motzkinDiscriminant, map_one]
  rfl

example :
    2 * X ^ 2 * (1 + X) *
        invSeqAvoidGF ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0],
          ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]} : Set (Fin 3 → ℕ)) =
      2 - 3 * X - 3 * X ^ 2 + (X - 2) * motzkinSquareRoot :=
  invSeqAvoidGF_nine_patterns _ motzkinSquareRoot_isSquareRoot.2 square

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

example :
    X ^ 2 * invSeqAvoidGF {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2],
        ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]} =
      1 - 2 * X - X ^ 2 + X ^ 3 - (1 - X) * motzkinSquareRoot :=
  invSeqAvoidGF_eight_radical_three _ (.inl rfl) _ motzkinSquareRoot_isSquareRoot.2 square

example :
    X ^ 2 * invSeqAvoidGF {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 2], ![1, 1, 0],
        ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]} =
      1 - 2 * X - X ^ 2 + X ^ 3 - (1 - X) * motzkinSquareRoot :=
  invSeqAvoidGF_eight_radical_three _ (.inr (.inl rfl)) _ motzkinSquareRoot_isSquareRoot.2 square

example :
    X ^ 2 * invSeqAvoidGF {![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0],
        ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]} =
      1 - 2 * X - X ^ 2 + X ^ 3 - (1 - X) * motzkinSquareRoot :=
  invSeqAvoidGF_eight_radical_three _ (.inr (.inr rfl)) _ motzkinSquareRoot_isSquareRoot.2 square

-- Doubling the high entry of the descent in `descentAtEnd` gives an extra avoider.
example :
    let e : Fin 6 → ℕ := ![0, 0, 1, 3, 3, 2]
    (∀ i, e i ≤ i) ∧ InvSeqContainsPattern e ![1, 1, 0] ∧
      ∀ p ∈ ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 2, 0],
        ![2, 0, 1], ![2, 1, 0]} : Set (Fin 3 → ℕ)), ¬ InvSeqContainsPattern e p := by
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton,
    invSeqContainsPattern_iff_exists_indices, InvSeqPatternSameOrder]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

-- The same suffix does not repair a forbidden triple in the prefix.
example : InvSeqContainsPattern (![0, 0, 0, 3, 3, 2] : Fin 6 → ℕ) ![0, 0, 0] := by
  rw [invSeqContainsPattern_iff_exists_indices]
  exact ⟨0, 1, 2, by decide, by decide, by simp [InvSeqPatternSameOrder]⟩

end MathlibExtTest.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqAvoidGFNinePatterns
