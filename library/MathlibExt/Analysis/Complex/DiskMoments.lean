/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import MathlibExt.Analysis.TaylorCoeffAtZero
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Area integrals of holomorphic functions

Polar integration with circle averages, for functions defined only locally on a disk or annulus.
-/

public section

open Metric Set MeasureTheory Real

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma angular_integral (F : ℂ → E) (r : ℝ) :
    (∫ θ in Ioo (-π) π, F (Complex.polarCoord.symm (r, θ))) =
      (2 * π) • circleAverage F 0 r := by
  have h (θ : ℝ) : Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
    simp [circleMap, Complex.exp_mul_I]
  simp_rw [h]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    circleAverage_eq_integral_add (f := F) (c := 0) (R := r) (-π),
    smul_inv_smul₀ (by positivity : 2 * π ≠ 0),
    intervalIntegral.integral_comp_add_right (fun θ => F (circleMap 0 r θ)),
    zero_add, show 2 * π + -π = π by ring]

/-- For `0 ≤ a ≤ b` and `F` continuous on `a ≤ ‖z‖ ≤ b` with values in a real normed
space, integrate over `a < ‖z‖ ≤ b` by integrating its circular means against `2πr dr`. -/
theorem integral_annulus_eq_circleAverage {F : ℂ → E} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hF : ContinuousOn F {z | ‖z‖ ∈ Icc a b}) :
    ∫ z in {z : ℂ | ‖z‖ ∈ Ioc a b}, F z = (2 * π) • ∫ r in a..b, r • circleAverage F 0 r := by
  have hp : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hi : IntegrableOn (fun p : ℝ × ℝ => p.1 • F (Complex.polarCoord.symm p))
      (Ioc a b ×ˢ Ioo (-π) π) := by
    refine (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (continuous_fst.continuousOn.smul (hF.comp hp.continuousOn ?_))).mono_set
        (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
    intro p h
    change ‖Complex.polarCoord.symm p‖ ∈ Icc a b
    rw [norm_polarCoord_symm, abs_of_nonneg (ha.trans h.1.1)]
    exact h.1
  have hm : MeasurableSet {z : ℂ | ‖z‖ ∈ Ioc a b} :=
    measurableSet_Ioc.preimage (continuous_norm (E := ℂ)).measurable
  rw [← integral_indicator hm,
    ← Complex.integral_comp_polarCoord_symm, _root_.polarCoord_target]
  trans ∫ p in Ioc a b ×ˢ Ioo (-π) π, p.1 • F (Complex.polarCoord.symm p)
  · rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    congr 1
    funext p
    by_cases hr : 0 < p.1
    · by_cases ht : p.2 ∈ Ioo (-π) π <;>
        simp [hr, ht, abs_of_pos hr, Set.indicator, and_comm]
    · have hle : p.1 ≤ a := (not_lt.mp hr).trans ha
      simp [hr, not_lt.mpr hle]
  · rw [Measure.volume_eq_prod, setIntegral_prod _ hi, intervalIntegral.integral_of_le hab,
      ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    simp only [integral_smul, angular_integral, smul_comm r]

/-- For `R ≥ 0` and `F` continuous on the closed disk of radius `R` about zero with
values in a real normed space, integrate over that disk by integrating the circular
means against `2πr dr` from zero to `R`. -/
theorem integral_closedBall_eq_circleAverage {F : ℂ → E} {R : ℝ} (hR : 0 ≤ R)
    (hF : ContinuousOn F (closedBall 0 R)) :
    ∫ z in closedBall (0 : ℂ) R, F z = (2 * π) • ∫ r in (0 : ℝ)..R, r • circleAverage F 0 r := by
  rw [← integral_annulus_eq_circleAverage le_rfl hR
    (hF.mono fun z hz => mem_closedBall_zero_iff.mpr hz.2)]
  apply setIntegral_congr_set
  have h0 : ∀ᵐ z : ℂ, z ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [h0] with z hz
  simp [norm_pos_iff.mpr hz]

open scoped ComplexConjugate
open MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted (taylorCoeff)

private lemma circleAverage_deriv_mul_conj_pow {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ (deriv f) (closedBall 0 r)) (m : ℕ) :
    circleAverage (fun z => deriv f z * conj z ^ m) 0 r =
      r ^ (2 * m) • ((m + 1 : ℂ) * taylorCoeff f (m + 1)) := by
  have hcircle : (∮ z in C(0, r), (z - 0)⁻¹ • (deriv f z * conj z ^ m)) =
      (r : ℂ) ^ (2 * m) • ∮ z in C(0, r), (1 / (z - 0) ^ (m + 1)) • deriv f z := by
    rw [← circleIntegral.integral_smul]
    refine circleIntegral.integral_congr hr.le fun z hz => ?_
    have hn : ‖z‖ = r := by simpa [mem_sphere] using hz
    have hne : z ≠ 0 := norm_pos_iff.mp (hn ▸ hr : 0 < ‖z‖)
    have hc : (r : ℂ) ^ 2 = z * conj z := by
      rw [mul_conj, normSq_eq_norm_sq, hn, ofReal_pow]
    simp only [sub_zero, smul_eq_mul, pow_mul, hc, mul_pow, pow_succ]
    field_simp
  rw [circleAverage_eq_circleIntegral hr.ne', hcircle,
    hf.circleIntegral_one_div_sub_center_pow_smul hr m, taylorCoeff, iteratedDeriv_succ',
    Nat.factorial_succ, Complex.real_smul, ofReal_pow]
  simp only [smul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  field_simp [I_ne_zero]

/-- For `f` holomorphic on the open unit disk, `0 ≤ R < 1`, and natural `m`, the
integral of `f'(z) (conj z)^m` on the closed disk of radius `R` about zero equals
`π R^(2(m+1))` times the Taylor coefficient of `f` at zero of index `m+1`. -/
theorem integral_deriv_mul_conj_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {R : ℝ} (hR : 0 ≤ R) (hR' : R < 1) (m : ℕ) :
    ∫ z in closedBall (0 : ℂ) R, deriv f z * conj z ^ m =
      (π * R ^ (2 * (m + 1))) • taylorCoeff f (m + 1) := by
  have hd := (hf.deriv isOpen_ball).mono (closedBall_subset_ball hR')
  rw [integral_closedBall_eq_circleAverage (F := fun z => deriv f z * conj z ^ m) hR
    (hd.continuousOn.mul (by fun_prop))]
  have h : (∫ r in (0 : ℝ)..R, r • circleAverage (fun z => deriv f z * conj z ^ m) 0 r) =
      ∫ r in (0 : ℝ)..R, r ^ (2 * m + 1) • ((m + 1 : ℂ) * taylorCoeff f (m + 1)) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr => ?_)
    rw [uIoc_of_le hR] at hr
    rw [circleAverage_deriv_mul_conj_pow hr.1 (hd.mono (closedBall_subset_closedBall hr.2)),
      smul_smul, pow_succ, mul_comm r]
  rw [h, intervalIntegral.integral_smul_const, integral_pow, zero_pow (by omega), sub_zero,
    smul_smul, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
  have hc : (m + 1 : ℂ) * taylorCoeff f (m + 1) =
      (m + 1 : ℝ) • taylorCoeff f (m + 1) := by simp [Complex.real_smul]
  rw [hc, smul_smul]
  congr 1
  push_cast
  field_simp
  ring

end Complex
