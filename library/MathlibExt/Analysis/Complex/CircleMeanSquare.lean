/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import MathlibExt.Analysis.TaylorCoeffAtZero
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Circle means of squared moduli

For a holomorphic function on the open unit disc, the mean of its squared modulus over the circle of
radius `r < 1` about `0` is `∑ |aₙ|² r²ⁿ`, where `aₙ` are its Taylor coefficients at `0`. The area
integral of a radial weight times a function, over a union of circles about `0`, is a radial
integral of the circle means of that function.
-/

@[expose] public section

open MeasureTheory Metric Set Real
open scoped ENNReal
open MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted (taylorCoeff)

namespace MathlibExt.Analysis.Complex.CircleMeanSquare

variable {k : ℂ → ℂ} {r : ℝ}

private theorem diffContOnCl_ball (hk : DifferentiableOn ℂ k (ball 0 1)) (hr1 : r < 1) :
    DiffContOnCl ℂ k (ball 0 r) :=
  (hk.mono (closedBall_subset_ball hr1)).diffContOnCl_ball subset_rfl

private theorem circleAverage_inv_pow_mul (hk : DifferentiableOn ℂ k (ball 0 1)) (hr0 : 0 < r)
    (hr1 : r < 1) (n : ℕ) :
    circleAverage (fun z => (z ^ n)⁻¹ * k z) 0 r = taylorCoeff k n := by
  have h := (diffContOnCl_ball hk hr1).circleIntegral_one_div_sub_center_pow_smul hr0 n
  have h2 : (∮ z in C(0, r), (z - 0)⁻¹ • ((z ^ n)⁻¹ * k z)) =
      ∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • k z := by
    congr 1
    ext z
    simp only [sub_zero, smul_eq_mul, one_div, pow_succ, mul_inv]
    ring
  have h3 : (2 * (π : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [circleAverage_eq_circleIntegral hr0.ne', h2, h, smul_smul, smul_eq_mul, taylorCoeff]
  field_simp

/-- If `k` is holomorphic on the unit disc, `n` is a positive natural number and `0 < r < 1`, then
`zⁿ k(z)` has mean `0` over the circle `|z| = r`. -/
theorem circleAverage_pow_mul (hk : DifferentiableOn ℂ k (ball 0 1)) (hr0 : 0 < r) (hr1 : r < 1)
    {n : ℕ} (hn : n ≠ 0) : circleAverage (fun z => z ^ n * k z) 0 r = 0 := by
  have h1 : DifferentiableOn ℂ (fun z => z ^ n * k z) (ball 0 1) :=
    (differentiableOn_id.pow n).mul hk
  have h2 := diffContOnCl_ball h1 hr1
  rw [← abs_of_pos hr0] at h2
  rw [h2.circleAverage]
  simp [hn]

private theorem fourierCoeffOn_circleMap (hr0 : 0 < r) (n : ℤ) :
    fourierCoeffOn two_pi_pos (fun θ => k (circleMap 0 r θ)) n =
      (r : ℂ) ^ n * circleAverage (fun z => z ^ (-n) * k z) 0 r := by
  rw [fourierCoeffOn_eq_integral, circleAverage_def, sub_zero, one_div, mul_smul_comm,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [fourier_coe_apply, smul_eq_mul, circleMap_zero]
  have h2 : (r * Complex.exp (θ * Complex.I)) ^ (-n) =
      (r : ℂ) ^ (-n) * Complex.exp (-(n * θ * Complex.I)) := by
    rw [mul_zpow, ← Complex.exp_int_mul]
    congr 2
    push_cast
    ring
  have h3 : (r : ℂ) ^ (-n) * (r : ℂ) ^ n = 1 := by
    rw [← zpow_add₀ (by exact_mod_cast hr0.ne')]
    simp
  have h4 : Complex.exp (2 * π * Complex.I * ((-n : ℤ) : ℂ) * θ / ((2 * π : ℝ) : ℂ)) =
      Complex.exp (-(n * θ * Complex.I)) := by
    congr 1
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  rw [h2, h4]
  linear_combination (-(Complex.exp (-(n * θ * Complex.I))) *
    k (r * Complex.exp (θ * Complex.I))) * h3

/-- If `k = ∑ aₙ zⁿ` on the unit disc, then `|k|²` has mean `∑ |aₙ|² r²ⁿ` on `|z| = r < 1`. -/
theorem hasSum_circleAverage_norm_sq (hk : DifferentiableOn ℂ k (ball 0 1)) (hr0 : 0 < r)
    (hr1 : r < 1) :
    HasSum (fun n => ‖taylorCoeff k n‖ ^ 2 * r ^ (2 * n))
      (circleAverage (fun z => ‖k z‖ ^ 2) 0 r) := by
  have hcont : Continuous fun θ => k (circleMap 0 r θ) := by
    rw [← continuousOn_univ]
    refine hk.continuousOn.comp (continuous_circleMap 0 r).continuousOn fun θ _ => ?_
    simp [abs_of_pos hr0, hr1]
  have hL2 : MemLp (fun θ => k (circleMap 0 r θ)) 2 (volume.restrict (Ioc 0 (2 * π))) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcont.continuousOn (s := Icc 0 (2 * π)))
    exact MemLp.of_bound hcont.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => hC θ (Ioc_subset_Icc_self hθ))
  have h7 : HasSum (fun i : ℤ =>
      ‖fourierCoeffOn two_pi_pos (fun θ => k (circleMap 0 r θ)) i‖ ^ 2)
      (circleAverage (fun z => ‖k z‖ ^ 2) 0 r) := by
    convert hasSum_sq_fourierCoeffOn two_pi_pos hL2 using 1
    rw [circleAverage_def, sub_zero]
  have hneg : ∀ n : ℤ, n ∉ Set.range ((↑) : ℕ → ℤ) →
      ‖fourierCoeffOn two_pi_pos (fun θ => k (circleMap 0 r θ)) n‖ ^ 2 = 0 := by
    intro n hn
    have hn' : n < 0 := by
      by_contra hcon
      exact hn ⟨n.toNat, Int.toNat_of_nonneg (not_lt.mp hcon)⟩
    have h5 := circleAverage_pow_mul hk hr0 hr1 (n := (-n).toNat) (by omega)
    have h6 : ∀ z : ℂ, z ^ (-n) = z ^ (-n).toNat := fun z => by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [fourierCoeffOn_circleMap hr0]
    simp only [h6, h5]
    simp
  refine ((Nat.cast_injective (R := ℤ)).hasSum_iff hneg).mpr h7 |>.congr_fun fun n => ?_
  have h8 : circleAverage (fun z => z ^ (-(n : ℤ)) * k z) 0 r = taylorCoeff k n := by
    rw [← circleAverage_inv_pow_mul hk hr0 hr1 n]
    simp only [zpow_neg, zpow_natCast]
  rw [Function.comp_apply, fourierCoeffOn_circleMap hr0, h8, norm_mul, mul_pow, mul_comm]
  congr 1
  simp only [zpow_natCast, norm_pow, Complex.norm_real, norm_eq_abs, abs_of_pos hr0]
  ring

/-- For `u`, `v` continuous on a circle about `0`, `mean (a + u + b v) = a + mean u + b mean v`. -/
theorem circleAverage_affine {u v : ℂ → ℝ} (hu : ContinuousOn u (sphere 0 |r|))
    (hv : ContinuousOn v (sphere 0 |r|)) (a b : ℝ) :
    circleAverage (fun z => a + (u z + b * v z)) 0 r =
      a + (circleAverage u 0 r + b * circleAverage v 0 r) := by
  have hv2 : ContinuousOn (fun z => b * v z) (sphere 0 |r|) := continuousOn_const.mul hv
  have h1 := circleAverage_fun_smul (a := b) (f := v) (c := 0) (R := r)
  simp only [smul_eq_mul] at h1
  rw [circleAverage_fun_add (f₁ := fun _ => a) (f₂ := fun z => u z + b * v z)
    (circleIntegrable_const _ _ _) (hu.add hv2).circleIntegrable', circleAverage_const,
    circleAverage_fun_add hu.circleIntegrable' hv2.circleIntegrable', h1]

private theorem integral_Ioo_circleMap (u : ℂ → ℝ) (r : ℝ) :
    ∫ θ in Ioo (-π) π, u (circleMap 0 r θ) = 2 * π * circleAverage u 0 r := by
  rw [circleAverage_eq_integral_add (-π), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_comp_add_right (fun θ => u (circleMap 0 r θ)) (-π),
    show 2 * π + -π = π by ring, zero_add, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ two_pi_pos.ne', one_mul]

/-- For `T ⊆ (0, ∞)` measurable, `u ≥ 0` continuous on `|z| ∈ T` and `w ≥ 0` measurable,
`∫_{|z| ∈ T} w(|z|) u(z) = ∫_T 2π r w(r) M(r) dr`, with `M(r)` the mean of `u` over `|z| = r`. -/
theorem lintegral_norm_mem_eq {u : ℂ → ℝ} {w : ℝ → ℝ} {T : Set ℝ} (hT : MeasurableSet T)
    (hT1 : T ⊆ Ioi 0) (hu : ContinuousOn u {z | ‖z‖ ∈ T}) (hu0 : ∀ z, ‖z‖ ∈ T → 0 ≤ u z)
    (hw : Measurable w) (hw0 : ∀ r ∈ T, 0 ≤ w r) :
    ∫⁻ z in {z : ℂ | ‖z‖ ∈ T}, ENNReal.ofReal (w ‖z‖ * u z) =
      ∫⁻ r in T, ENNReal.ofReal (2 * π * r * w r * circleAverage u 0 r) := by
  have hTm : MeasurableSet {z : ℂ | ‖z‖ ∈ T} := measurable_norm hT
  have hcirc : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    intro p
    rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
    push_cast
    rfl
  have h1 : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
      ({z : ℂ | ‖z‖ ∈ T}.indicator fun z => ENNReal.ofReal (w ‖z‖ * u z))
        (Complex.polarCoord.symm p) =
      ∫⁻ p in T ×ˢ Ioo (-π) π, ENNReal.ofReal (p.1 * w p.1 * u (circleMap 0 p.1 p.2)) := by
    have hsub : T ×ˢ Ioo (-π) π ⊆ polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      exact ⟨hT1 hr, hθ⟩
    rw [← lintegral_indicator (hT.prod measurableSet_Ioo),
      ← lintegral_indicator polarCoord.open_target.measurableSet]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ T ×ˢ Ioo (-π) π
    · have hr : 0 < p.1 := hT1 hp.1
      rw [indicator_of_mem hp, indicator_of_mem (hsub hp), hcirc, indicator_of_mem, smul_eq_mul,
        ← ENNReal.ofReal_mul hr.le]
      · simp only [norm_circleMap_zero, abs_of_pos hr]
        congr 1
        ring
      · simp only [mem_ofPred_eq, norm_circleMap_zero, abs_of_pos hr]
        exact hp.1
    · rw [indicator_of_notMem hp]
      by_cases hp2 : p ∈ polarCoord.target
      · rw [indicator_of_mem hp2, hcirc, indicator_of_notMem, smul_zero]
        have hp1 : 0 < p.1 := hp2.1
        simp only [mem_ofPred_eq, norm_circleMap_zero, abs_of_pos hp1]
        exact fun h => hp ⟨h, hp2.2⟩
      · rw [indicator_of_notMem hp2]
  have hmem : ∀ r ∈ T, ∀ θ, ‖circleMap 0 r θ‖ ∈ T := by
    intro r hr θ
    rwa [norm_circleMap_zero, abs_of_pos (hT1 hr)]
  have hcont : ContinuousOn (fun p : ℝ × ℝ => u (circleMap 0 p.1 p.2)) (T ×ˢ univ) := by
    refine hu.comp (Continuous.continuousOn ?_) fun p hp => hmem p.1 hp.1 p.2
    simp only [circleMap]
    fun_prop
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal
      (p.1 * w p.1 * u (circleMap 0 p.1 p.2)))
      ((volume.prod volume).restrict (T ×ˢ Ioo (-π) π)) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable (AEMeasurable.mul ?_ ?_)
    · exact (measurable_fst.mul (hw.comp measurable_fst)).aemeasurable
    · exact (hcont.mono (prod_mono_right (subset_univ _))).aemeasurable (hT.prod measurableSet_Ioo)
  rw [← lintegral_indicator hTm, ← Complex.lintegral_comp_polarCoord_symm, h1,
    Measure.volume_eq_prod, setLIntegral_prod _ hmeas]
  refine setLIntegral_congr_fun hT fun r hr => ?_
  have hc : Continuous fun θ => u (circleMap 0 r θ) := by
    rw [← continuousOn_univ]
    exact hu.comp (continuous_circleMap 0 r).continuousOn fun θ _ => hmem r hr θ
  have hrw : 0 ≤ r * w r := mul_nonneg (hT1 hr).le (hw0 r hr)
  calc ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (r * w r * u (circleMap 0 r θ))
      = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (r * w r) * ENNReal.ofReal (u (circleMap 0 r θ)) :=
        lintegral_congr fun θ => ENNReal.ofReal_mul hrw
    _ = ENNReal.ofReal (r * w r) * ENNReal.ofReal (∫ θ in Ioo (-π) π, u (circleMap 0 r θ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ofReal_integral_eq_lintegral_ofReal]
        · exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        · exact .of_forall fun θ => hu0 _ (hmem r hr θ)
    _ = _ := by
        rw [integral_Ioo_circleMap, ← ENNReal.ofReal_mul hrw]
        congr 1
        ring

end MathlibExt.Analysis.Complex.CircleMeanSquare
