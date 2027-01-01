/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PolynomialWeights

/-!
# The polynomial weights algorithm

`polynomialWeights_spec` records the update and the conditions under which the output of
`polynomialWeights` is a probability distribution.
-/

public section

namespace Cslib.MachineLearning.PolynomialWeights

/-- **Multiplicative weights (polynomial weights).** On a finite set `K` of experts, for a real
rate `η` and real losses `ℓₜ(i)`, the weights start at `1` and satisfy
`wₜ₊₁(i) = wₜ(i) (1 - η ℓₜ(i))`. The output `pₜ(i) = wₜ(i) / ∑ⱼ wₜ(j)` is read as zero
when the total weight is zero.

If `K` is nonempty and all update factors are positive, the weights stay positive and each
output has nonnegative entries summing to one. For `0 ≤ η ≤ 1/2` and losses in `[-1,1]`,
every factor is at least `1/2`. At rate zero all weights remain `1`. Without restrictions on
the rate and losses the output need not be a probability distribution. -/
theorem polynomialWeights_spec {K : Type*} [Fintype K] :
    (∀ (η : ℝ) (ℓ : ℕ → K → ℝ),
      (∀ i, weight η ℓ 0 i = 1) ∧
      (∀ t i, weight η ℓ (t + 1) i = weight η ℓ t i * (1 - η * ℓ t i)) ∧
      (∀ t i, polynomialWeights η ℓ t i = weight η ℓ t i / ∑ j, weight η ℓ t j) ∧
      (∀ t, ∑ j, weight η ℓ t j = 0 → ∀ i, polynomialWeights η ℓ t i = 0) ∧
      (Nonempty K → (∀ t i, 0 < 1 - η * ℓ t i) → ∀ t,
        (∀ i, 0 < weight η ℓ t i) ∧ (∀ i, 0 ≤ polynomialWeights η ℓ t i) ∧
          ∑ i, polynomialWeights η ℓ t i = 1) ∧
      (η ∈ Set.Icc 0 (1 / 2) → (∀ t i, ℓ t i ∈ Set.Icc (-1 : ℝ) 1) →
        ∀ t i, 1 / 2 ≤ 1 - η * ℓ t i)) ∧
    (∀ (ℓ : ℕ → K → ℝ) t i, weight 0 ℓ t i = 1) ∧
    (∃ (η : ℝ) (ℓ : ℕ → K → ℝ) (t : ℕ),
      ¬ ((∀ i, 0 ≤ polynomialWeights η ℓ t i) ∧ ∑ i, polynomialWeights η ℓ t i = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro η ℓ
    refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
    · intro t h i
      rw [polynomialWeights, h, div_zero]
    · intro hK h t
      have hlt : ∀ s < t, ∀ i, η * ℓ s i < 1 := fun s _ i => sub_pos.mp (h s i)
      have hw := weight_pos hlt
      exact ⟨hw, fun i => div_nonneg (hw i).le (Finset.sum_nonneg fun j _ => (hw j).le),
        sum_polynomialWeights hlt⟩
    · intro hη hℓ t i
      have h := (mul_le_of_le_one_right hη.1 (hℓ t i).2).trans hη.2
      simpa only [sub_half] using sub_le_sub_left h 1
  · intro ℓ t i
    simp [weight_eq_prod]
  · refine ⟨1, fun _ _ => 1, 1, ?_⟩
    simp [polynomialWeights, weight]

end Cslib.MachineLearning.PolynomialWeights
