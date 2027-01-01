/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.LipschitzSDE

/-! # Tests for strong solutions of SDEs with Lipschitz coefficients -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open MathlibExt.Probability.LipschitzSDEWanted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ℝ≥0 → Ω → ℝ}

-- Existence for a linear and a nondifferentiable coefficient, with no completeness of `F`.
example (hB : IsBrownianReal B P) (hBcont : ∀ ω, Continuous fun t ↦ B t ω) (hBF : Adapted F B)
    (hBindep : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P) :
    ∃ X : ℝ≥0 → Ω → ℝ, Adapted F X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧
      ∀ t : ℝ≥0, ∀ᵐ ω ∂P, X t ω = 1 + itoIntegral P F B (fun u ω ↦ 2 * X u ω) t ω +
        ∫ u in (0 : ℝ)..t, |X u.toNNReal ω| := by
  have hσ : LipschitzWith 2 fun x : ℝ ↦ 2 * x :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq, ← mul_sub, abs_mul]
  have hb : LipschitzWith 2 fun x : ℝ ↦ |x| :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have := abs_abs_sub_abs_le x y
      simp only [Real.dist_eq, NNReal.coe_ofNat]
      linarith [abs_nonneg (x - y)]
  obtain ⟨X, hX, hXc, -, hXe⟩ :=
    (sde_lipschitz_existsUnique hB hBcont hBF hBindep hσ hb 1).1
  exact ⟨X, hX, hXc, hXe⟩

-- Without noise, uniqueness identifies every solution of `dX = X dt`, `X_0 = 1` with `exp`.
example (hB : IsBrownianReal B P) (hBcont : ∀ ω, Continuous fun t ↦ B t ω) (hBF : Adapted F B)
    (hBindep : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted F X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hX2 : ∀ t : ℝ≥0, ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖X u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (hXe : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, X t ω = 1 + itoIntegral P F B (fun _ _ ↦ 0) t ω +
      ∫ u in (0 : ℝ)..t, X u.toNNReal ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Real.exp t := by
  refine (sde_lipschitz_existsUnique (K := 1) hB hBcont hBF hBindep
    (LipschitzWith.of_dist_le_mul fun x y ↦ by simp : LipschitzWith 1 fun _ : ℝ ↦ (0 : ℝ))
    LipschitzWith.id 1).2 X (fun t _ ↦ Real.exp t) ⟨hX, hXc, hX2, hXe⟩
    ⟨fun _ ↦ measurable_const, fun _ ↦ by fun_prop, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [lintegral_const, measure_univ, mul_one]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.exp t ^ 2) * ENNReal.ofReal t)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
    calc _ ≤ ∫⁻ _u in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp t ^ 2) :=
          setLIntegral_mono measurable_const fun u hu ↦ by
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
              Real.coe_toNNReal _ hu.1.le]
            gcongr
            exact hu.2
      _ = _ := by simp
  · filter_upwards [itoIntegral_deterministic_eq hB hBF hBindep
      (contDiff_const (c := (0 : ℝ))) t] with ω hω
    have h1 : ∫ u in (0 : ℝ)..t, id (Real.exp u.toNNReal) = Real.exp t - 1 := by
      rw [intervalIntegral.integral_congr (g := Real.exp) fun u hu ↦ ?_, integral_exp,
        Real.exp_zero]
      rw [Set.uIcc_of_le t.coe_nonneg] at hu
      simp [Real.coe_toNNReal _ hu.1]
    rw [hω, h1]
    simp
