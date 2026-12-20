/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.QuasiPowerHigherCumulants

/-!
# Higher cumulants of a shrinking bounded random variable

Apply the quasi-power estimate to a bounded random variable scaled by `1 / (n + 1)`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics

namespace MathlibExtTest.Combinatorics.QuasiPowerHigherCumulants

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y) (hBound : ∀ ω, |Y ω| ≤ 1) :
    (fun n : ℕ ↦ iteratedDeriv 3 (fun z ↦
      Complex.log (complexMGF (fun ω ↦ Y ω * ((n : ℝ) + 1)⁻¹) μ z)) 0)
      =O[atTop] (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
  let a (n : ℕ) : ℝ := (n : ℝ) + 1
  let X (n : ℕ) (ω : Ω) : ℝ := Y ω * (a n)⁻¹
  have ha₁ (n : ℕ) : 1 ≤ a n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have ha (n : ℕ) : 0 < a n := zero_lt_one.trans_le (ha₁ n)
  have hInv (n : ℕ) : (a n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (ha₁ n)
  have hTop : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hX (n : ℕ) : Measurable (X n) := hY.mul_const _
  have hScaled (n : ℕ) (ω : Ω) : |X n ω| ≤ (a n)⁻¹ := by
    dsimp only [X]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (ha n))]
    simpa using mul_le_mul_of_nonneg_right (hBound ω) (inv_nonneg.mpr (ha n).le)
  have hInt (n : ℕ) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
      Integrable (fun ω ↦ Real.exp (t * X n ω)) μ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp 1) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      t * X n ω ≤ |t * X n ω| := le_abs_self _
      _ = |t| * |X n ω| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
        ((hScaled n ω).trans (hInv n)) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have hQuasi (n : ℕ) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      ‖complexMGF (X n) μ z - 1‖ ≤ 2 * (a n)⁻¹ := by
    have hz₁ : ‖z‖ ≤ 1 := le_of_lt (by simpa [Metric.mem_ball] using hz)
    have hNorm (ω : Ω) : ‖z * (X n ω : ℂ)‖ ≤ (a n)⁻¹ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        ‖z‖ * |X n ω| ≤ 1 * (a n)⁻¹ :=
          mul_le_mul hz₁ (hScaled n ω) (abs_nonneg _) zero_le_one
        _ = (a n)⁻¹ := one_mul _
    have hExp : Integrable (fun ω ↦ Complex.exp (z * (X n ω : ℂ))) μ := by
      refine Integrable.of_bound (by fun_prop) (Real.exp 1) (Eventually.of_forall fun ω ↦ ?_)
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((hNorm ω).trans (hInv n)))
    have hIntegral : complexMGF (X n) μ z - 1 =
        ∫ ω, (Complex.exp (z * (X n ω : ℂ)) - 1) ∂μ := by
      rw [integral_sub hExp (integrable_const 1)]
      simp [complexMGF]
    rw [hIntegral]
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall fun ω ↦
      (Complex.norm_exp_sub_one_le ((hNorm ω).trans (hInv n))).trans
        (mul_le_mul_of_nonneg_left (hNorm ω) (by norm_num : (0 : ℝ) ≤ 2)))
  have hApprox : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖complexMGF (X n) μ z / Complex.exp ((a n : ℂ) * 0 + 0) - 1‖ ≤
        C * (a n)⁻¹ :=
    ⟨2, Eventually.of_forall fun n z hz ↦ by simpa using hQuasi n z hz⟩
  simpa [a, X] using
    MathlibExt.Combinatorics.QuasiPowerHigherCumulantsWanted.higher_cumulants_of_quasi_power
      (μ := μ) 1 zero_lt_one X hX hInt 0 0
      ⟨2, by norm_num, differentiableOn_const 0, differentiableOn_const 0⟩
      a a ha ha hTop hTop hApprox 3 le_rfl

end MathlibExtTest.Combinatorics.QuasiPowerHigherCumulants
