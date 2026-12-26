/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerIterateBlockDigits
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.IntervalCases

/-!
# Tests for addition across four zero Zeckendorf digits

The finite examples force each alternative of `zeckOdometer_iterate_block_digits` with a
nonzero lower prefix and a one immediately above the zero window. Infinite admissible tails
also exercise the theorem.

## References

* Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
  An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
  (2024), Article 24.3.2, Lemma 11.
-/

namespace MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerIterateBlockDigits

open MetaMathlibExt

private theorem zeckendorf_three : Nat.zeckendorf 3 = [4] :=
  Nat.zeckendorf_sum_fib (l := [4]) (by unfold List.IsZeckendorfRep; decide)

private theorem zeckendorf_four : Nat.zeckendorf 4 = [4, 2] :=
  Nat.zeckendorf_sum_fib (l := [4, 2]) (by unfold List.IsZeckendorfRep; decide)

private theorem zeckendorf_fourteen : Nat.zeckendorf 14 = [7, 2] :=
  Nat.zeckendorf_sum_fib (l := [7, 2]) (by unfold List.IsZeckendorfRep; decide)

private theorem zeckendorf_seventeen : Nat.zeckendorf 17 = [7, 4, 2] :=
  Nat.zeckendorf_sum_fib (l := [7, 4, 2]) (by unfold List.IsZeckendorfRep; decide)

private theorem zeckendorf_eighteen : Nat.zeckendorf 18 = [7, 5] :=
  Nat.zeckendorf_sum_fib (l := [7, 5]) (by unfold List.IsZeckendorfRep; decide)

/-- The infinite sequence with ones at index `2` and at the odd indices from `7` on: the window
`3, 4, 5, 6` is zero and the digit `7 = ℓ + 5` just above it is one (`ℓ = 2`). -/
private def tail : ℕ → Bool := fun i => decide (i = 2 ∨ (7 ≤ i ∧ i % 2 = 1))

private theorem tail_mem : tail ∈ zeckAdic := by
  refine ⟨rfl, rfl, fun i => ?_⟩
  simp only [tail, decide_eq_false_iff_not]
  omega

private theorem tail_window : ∀ k, 1 ≤ k → k ≤ 4 → tail (2 + k) = false := by
  intro k hk1 hk4
  interval_cases k <;> rfl

-- Adding `r = 3 = F₄` (case `r_ℓ = 0`) to the infinite sequence: in either case of the theorem
-- the digit `3` of `x + 3` is zero and one of the digits `4`, `5` is one.
example : zeckOdometer^[3] tail 3 = false ∧
    (zeckOdometer^[3] tail 4 = true ∨ zeckOdometer^[3] tail 5 = true) := by
  rcases zeckOdometer_iterate_block_digits tail_mem (ℓ := 2) (r := 3) le_rfl tail_window
      (by rw [zeckendorf_three]; decide) (by decide) with h | h
  · rw [zeckendorf_three] at h
    exact ⟨h 1 le_rfl (by decide), Or.inl (h 2 (by decide) (by decide))⟩
  · exact ⟨h.1, Or.inr h.2⟩

-- Adding `r = 4 = F₄ + F₂` (case `r_ℓ = 1`) to the infinite sequence gives the same conclusion.
example : zeckOdometer^[4] tail 3 = false ∧
    (zeckOdometer^[4] tail 4 = true ∨ zeckOdometer^[4] tail 5 = true) := by
  rcases zeckOdometer_iterate_block_digits tail_mem (ℓ := 2) (r := 4) le_rfl tail_window
      (by rw [zeckendorf_four]; decide) (by decide) with h | h
  · rw [zeckendorf_four] at h
    exact ⟨h 1 le_rfl (by decide), Or.inl (h 2 (by decide) (by decide))⟩
  · exact ⟨h.1, Or.inr h.2⟩

private theorem fourteen_mem : zeckAdicOfNat 14 ∈ zeckAdic := by
  have h : zeckAdicOfNat 14 = fun i => decide (i = 7 ∨ i = 2) := by
    funext i
    rw [zeckAdicOfNat, zeckendorf_fourteen]
    simp
  rw [h]
  refine ⟨rfl, rfl, fun i => ?_⟩
  simp only [decide_eq_false_iff_not]
  omega

private theorem fourteen_window : ∀ k, 1 ≤ k → k ≤ 4 → zeckAdicOfNat 14 (2 + k) = false := by
  intro k hk1 hk4
  rw [zeckAdicOfNat, zeckendorf_fourteen]
  interval_cases k <;> decide

-- First case. For `x = i(14) = i(F₇ + F₂)` and `r = 3`, the digit `5` of `x + 3 = i(17)` is
-- zero, so the second case is excluded and the digits `3, 4, 6` of `x + 3` are those of `r`.
example : zeckOdometer^[3] (zeckAdicOfNat 14) 3 = false ∧
    zeckOdometer^[3] (zeckAdicOfNat 14) 4 = true ∧
    zeckOdometer^[3] (zeckAdicOfNat 14) 6 = false := by
  have h5 : zeckOdometer^[3] (zeckAdicOfNat 14) 5 = false := by
    rw [zeckOdometer_iterate_zeckAdicOfNat, zeckAdicOfNat, show 14 + 3 = 17 from rfl,
      zeckendorf_seventeen]
    decide
  rcases zeckOdometer_iterate_block_digits fourteen_mem (ℓ := 2) (r := 3) le_rfl fourteen_window
      (by rw [zeckendorf_three]; decide) (by decide) with h | h
  · rw [zeckendorf_three] at h
    exact ⟨h 1 le_rfl (by decide), h 2 (by decide) (by decide), h 4 (by decide) le_rfl⟩
  · exact absurd (h5.symm.trans h.2) (by decide)

-- Second case. For `x = i(14)` and `r = 4`, the digit `4` of `x + 4 = i(18) = i(F₇ + F₅)`
-- is zero although `r₄ = 1`, so the first case is excluded and `(x + 4)₃ = 0`, `(x + 4)₅ = 1`.
example : zeckOdometer^[4] (zeckAdicOfNat 14) 3 = false ∧
    zeckOdometer^[4] (zeckAdicOfNat 14) 5 = true := by
  have h4 : zeckOdometer^[4] (zeckAdicOfNat 14) 4 = false := by
    rw [zeckOdometer_iterate_zeckAdicOfNat, zeckAdicOfNat, show 14 + 4 = 18 from rfl,
      zeckendorf_eighteen]
    decide
  rcases zeckOdometer_iterate_block_digits fourteen_mem (ℓ := 2) (r := 4) le_rfl fourteen_window
      (by rw [zeckendorf_four]; decide) (by decide) with h | h
  · have h' := h 2 (by decide) (by decide)
    rw [zeckendorf_four] at h'
    exact absurd (h4.symm.trans h') (by decide)
  · exact h

end MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerIterateBlockDigits
