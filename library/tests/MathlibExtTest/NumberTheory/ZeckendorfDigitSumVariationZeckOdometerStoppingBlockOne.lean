/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerStoppingBlockOne

/-!
# Tests for the stopping condition for a block of size one

Concrete shifts with low, singleton-block and high Fibonacci summands exercise the low-digit
agreement and high-digit preservation on infinite alternating tails.

## References

* Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
  An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
  (2024), Article 24.3.2, Corollary 12.
-/

namespace MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerStoppingBlockOne

open MetaMathlibExt

-- With `ℓ = 2`, the shift `r = 40 = F₉ + F₅ + F₂` has low part `r̃ = F₂ = 1`, the block `F₅`
-- and a high part `F₉`. The input has ones at all even indices from `8` on, so adding `F₉`
-- carries upwards forever. One odometer step sets digit `2`, and the theorem transports this
-- to `x + 40`. It also keeps the one at index `8` of `x + 6`.
example :
    let x := fun i : ℕ => decide (8 ≤ i ∧ i % 2 = 0)
    zeckOdometer^[40] x 2 = true ∧ zeckOdometer^[40] x 3 = false ∧
      zeckOdometer^[6] x 8 = true := by
  intro x
  have hx : x ∈ zeckAdic := by
    refine ⟨rfl, rfl, fun i => ?_⟩
    simp only [x, decide_eq_false_iff_not]
    omega
  have hr : Nat.zeckendorf 40 = [9, 5, 2] :=
    Nat.zeckendorf_sum_fib (l := [9, 5, 2]) (by unfold List.IsZeckendorfRep; decide)
  have h := zeckOdometer_stopping_block_one hx (ℓ := 2) (r := 40) le_rfl
    (fun i h₁ h₂ => by simp only [x, decide_eq_false_iff_not]; omega)
    (by rw [hr]; decide) (by rw [hr]; decide) (by rw [hr]; decide)
  rw [hr] at h
  have h2 : zeckOdometer x 2 = true :=
    zeckOdometer_apply_eq_true_iff.mpr (Or.inl ⟨⟨le_rfl, rfl, rfl⟩, fun i hi h => by omega⟩)
  have h3 : zeckOdometer x 3 = false := by
    cases h : zeckOdometer x 3
    · rfl
    · rcases zeckOdometer_apply_eq_true_iff.mp h with ⟨-, hmin⟩ | ⟨hx3, -⟩
      · exact absurd ⟨le_rfl, rfl, rfl⟩ (hmin 2 (by decide))
      · exact absurd hx3 (by decide)
  exact ⟨(h.2 2 le_rfl (by decide)).1.trans ((h.2 2 le_rfl (by decide)).2.trans h2),
    (h.2 3 (by decide) (by decide)).1.trans ((h.2 3 (by decide) (by decide)).2.trans h3),
    (h.1 8 (by decide)).1.trans ((h.1 8 (by decide)).2.trans rfl)⟩

-- With `ℓ = 3`, the shift `r = 65 = F₁₀ + F₆ + F₃` has low part `r̃ = F₃ = 2`, which carries
-- into the one at index `2` of the input. Adding the high part `F₁₀` to the odd tail from
-- index `9` carries upwards. On the digits `2` to `5`, adding `r` therefore acts like adding
-- `r̃ = 2`. Adding `r̃ + F₆ = 10` keeps every digit from index `7` on.
example :
    let x := fun i : ℕ => decide (i = 2 ∨ (9 ≤ i ∧ i % 2 = 1))
    (∀ k, 2 ≤ k → k ≤ 5 → zeckOdometer^[65] x k = zeckOdometer^[2] x k) ∧
      ∀ k, 7 ≤ k → zeckOdometer^[10] x k = x k := by
  intro x
  have hx : x ∈ zeckAdic := by
    refine ⟨rfl, rfl, fun i => ?_⟩
    simp only [x, decide_eq_false_iff_not]
    omega
  have hr : Nat.zeckendorf 65 = [10, 6, 3] :=
    Nat.zeckendorf_sum_fib (l := [10, 6, 3]) (by unfold List.IsZeckendorfRep; decide)
  have h := zeckOdometer_stopping_block_one hx (ℓ := 3) (r := 65) (by decide)
    (fun i h₁ h₂ => by simp only [x, decide_eq_false_iff_not]; omega)
    (by rw [hr]; decide) (by rw [hr]; decide) (by rw [hr]; decide)
  rw [hr] at h
  exact ⟨fun k hk₁ hk₂ => (h.2 k hk₁ hk₂).1.trans (h.2 k hk₁ hk₂).2,
    fun k hk => (h.1 k hk).1.trans (h.1 k hk).2⟩

end MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerStoppingBlockOne
