/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VovkAzouryWarmuth

/-!
# Tests for the Vovk–Azoury–Warmuth forecaster

* One round in dimension `1`, with `λ = 1`, the vectors `x t = 1` and the first target `y 0 = 2`:
  the forecast of round `1` is `2 / 3`, while the ridge prediction from the same data,
  `x 1ᵀ (A 1)⁻¹ b 1`, is `1`, so the two differ.
* The zero comparator: the cumulative square loss is at most `∑ (y t)² + ∑ (y t)² x tᵀ A⁻¹ x t`.
* The regret bound in dimension `1` with `(x t)² ≤ 1` and `(y t)² ≤ 1`.
* The regret bound with no condition on the vectors, for `(y t)² ≤ 1`.
-/

namespace CSLibExtTest.MachineLearning.VovkAzouryWarmuth

open Matrix Finset Cslib.MachineLearning.LinearBandit Cslib.MachineLearning.VovkAzouryWarmuth

/-- The vectors `x t = 1` in dimension `1`. -/
def ones : ℕ → Fin 1 → ℝ := fun _ _ => 1

/-- The targets: `y 0 = 2` and `y t = 0` afterwards. -/
def targets : ℕ → ℝ := fun t => if t = 0 then 2 else 0

theorem gram_two : ellipticalGram ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ones 2 =
    (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  simp [ellipticalGram, sum_range_succ, ones, vecMulVec_apply]
  norm_num

theorem gram_one : ellipticalGram ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ones 1 =
    (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  simp [ellipticalGram, ones, vecMulVec_apply]
  norm_num

theorem inv_smul_one {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  apply inv_eq_left_inv
  rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ hc, one_smul]

/-- The forecast of round `1` is `2 / 3`. -/
theorem forecast_one : forecast 1 ones targets 1 = 2 / 3 := by
  rw [forecast, gram_two, inv_smul_one (by norm_num)]
  simp [ones, targets, dotProduct, mulVec]
  norm_num

/-- The ridge prediction of round `1` from the same data is `1`, not the forecast `2 / 3`. -/
example :
    ones 1 ⬝ᵥ ((ellipticalGram ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ones 1)⁻¹ *ᵥ
      ∑ s ∈ range 1, targets s • ones s) = 1 ∧
      forecast 1 ones targets 1 ≠ 1 := by
  refine ⟨?_, by rw [forecast_one]; norm_num⟩
  rw [gram_one, inv_smul_one (by norm_num)]
  simp [ones, targets, dotProduct, mulVec]

/-- The zero comparator. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ)
    (y : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, (forecast lam x y t - y t) ^ 2 ≤
      ∑ t ∈ range T, y t ^ 2 +
        ∑ t ∈ range T, y t ^ 2 *
          (x t ⬝ᵥ ((ellipticalGram (lam • (1 : Matrix ι ι ℝ)) x (t + 1))⁻¹ *ᵥ x t)) := by
  have h := (sum_sq_forecast_sub_add_eq hlam x y T 0).2
  simpa using h

/-- The regret bound in dimension `1` with `(x t)² ≤ 1` and `(y t)² ≤ 1`. -/
example {lam : ℝ} (hlam : 0 < lam) (x : ℕ → Fin 1 → ℝ) (y : ℕ → ℝ) (T : ℕ) (u : Fin 1 → ℝ)
    (hx : ∀ t < T, x t 0 ^ 2 ≤ 1) (hy : ∀ t < T, y t ^ 2 ≤ 1) :
    ∑ t ∈ range T, (forecast lam x y t - y t) ^ 2 - ∑ t ∈ range T, (u ⬝ᵥ x t - y t) ^ 2 ≤
      lam * u 0 ^ 2 + Real.log (1 + T / lam) := by
  have h := (regret_le hlam x y T u (Y := 1) fun t ht => by simpa using hy t ht).2 1
    fun t ht => by simpa [dotProduct, sq] using hx t ht
  simpa [dotProduct, sq] using h

/-- The regret bound with no condition on the vectors, for `(y t)² ≤ 1`. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ)
    (y : ℕ → ℝ) (T : ℕ) (u : ι → ℝ) (hy : ∀ t < T, y t ^ 2 ≤ 1) :
    ∑ t ∈ range T, (forecast lam x y t - y t) ^ 2 - ∑ t ∈ range T, (u ⬝ᵥ x t - y t) ^ 2 ≤
      lam * (u ⬝ᵥ u) + Real.log
        ((ellipticalGram (lam • (1 : Matrix ι ι ℝ)) x T).det / lam ^ Fintype.card ι) := by
  simpa using (regret_le hlam x y T u (Y := 1) fun t ht => by simpa using hy t ht).1

#print axioms forecast_one

end CSLibExtTest.MachineLearning.VovkAzouryWarmuth
