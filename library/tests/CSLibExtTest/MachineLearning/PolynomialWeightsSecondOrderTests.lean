/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PolynomialWeightsSecondOrder

/-!
# Tests for the second-order regret bound of polynomial weights

* With one expert, `log 1 = 0` and the bound reads `∑ₜ ⟨pₜ, ℓₜ⟩ ≤ ∑ₜ ℓₜ + η ∑ₜ ℓₜ²`.
* With two experts, one round, `η = 1/2` and the losses `1` for `true` and `0` for `false`, the
  algorithm plays `1/2` on each expert and suffers `1/2`, and the bound against `false` is
  `1/2 ≤ 0 + 0 + 2 log 2`.
-/

namespace CSLibExtTest.MachineLearning.PolynomialWeightsSecondOrder

open Cslib.MachineLearning.PolynomialWeights Finset

example {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) (ℓ : ℕ → Unit → ℝ) (T : ℕ)
    (hℓ : ∀ t < T, ∀ j, ℓ t j ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ t ∈ range T, ∑ j, polynomialWeights η ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t () + η * ∑ t ∈ range T, ℓ t () ^ 2 := by
  simpa using polynomialWeights_regret_sq hη hη2 hℓ ()

/-- The loss `1` for `true` and `0` for `false`, in every round. -/
def oneZero : ℕ → Bool → ℝ := fun _ b => if b then 1 else 0

theorem oneZero_mem (t : ℕ) (_ : t < 1) (j : Bool) : oneZero t j ∈ Set.Icc (-1 : ℝ) 1 := by
  cases j <;> norm_num [oneZero]

theorem loss_round_zero :
    ∑ t ∈ range 1, ∑ j, polynomialWeights (1 / 2) oneZero t j * oneZero t j = 1 / 2 := by
  simp [polynomialWeights, weight, oneZero]
  norm_num

example : (1 : ℝ) / 2 ≤ 2 * Real.log 2 := by
  have h := polynomialWeights_regret_sq (by norm_num) le_rfl oneZero_mem false
  rw [loss_round_zero] at h
  simpa [oneZero, div_eq_mul_inv, mul_comm] using h

end CSLibExtTest.MachineLearning.PolynomialWeightsSecondOrder
