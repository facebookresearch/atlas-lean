/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.BergmanPlateaux.ExitObstruction
public import MathlibExt.Analysis.Complex.PoissonIntegralDirichlet
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Angular means and area norm

Apply the Poisson formula to the square of an analytic function. The majorant for its
squared modulus is harmonic, so taking another angular mean eliminates the kernel.
A compact annulus then gives the required lower bound on the area integral.
-/

open MeasureTheory Metric Set Real InnerProductSpace Filter
open scoped ENNReal

noncomputable section

namespace MathlibExt.Analysis.BergmanPlateaux

variable {r R : ℝ} {g : ℂ → ℂ}

/-- For a positive radius `R`, the Poisson integral of `u` on the circle about zero
equals its angular mean at the center, with both integrals interpreted as zero if undefined. -/
public theorem poisson_center (hR : 0 < R) (u : ℂ → ℝ) :
    Complex.poissonIntegral u 0 R 0 = circleAverage u 0 R := by
  apply circleAverage_congr_sphere
  rw [abs_of_pos hR]
  intro z hz
  have he := mem_sphere_zero_iff_norm.mp hz
  simp [poissonKernel_eq_of_mem_sphere hz, he, hR.ne']

/-- On a concentric circle of radius `0 ≤ r < R`, the Poisson integral of data integrable
on the outer circle is continuous and has the same angular mean as the data. -/
public theorem poisson_inner (hr : 0 ≤ r) (hrR : r < R) {u : ℂ → ℝ}
    (hu : CircleIntegrable u 0 R) :
    ContinuousOn (Complex.poissonIntegral u 0 R) (sphere 0 r) ∧
    circleAverage (Complex.poissonIntegral u 0 R) 0 r = circleAverage u 0 R := by
  have hR := hr.trans_lt hrR
  have hsub : closedBall (0 : ℂ) |r| ⊆ (sphere 0 |R|)ᶜ := by
    rw [abs_of_nonneg hr, abs_of_pos hR]
    exact fun z hz h => (mem_ball.mp (closedBall_subset_ball hrR hz)).ne (mem_sphere.mp h)
  have hh := (Complex.harmonicOnNhd_poissonIntegral hu).mono hsub
  refine ⟨?_, hh.circleAverage_eq.trans (poisson_center hR _)⟩
  rw [abs_of_nonneg hr] at hsub
  exact fun z hz => (Complex.continuousAt_poissonIntegral hu
    (hsub (sphere_subset_closedBall hz))).continuousWithinAt

private theorem mean_mono (hg : DifferentiableOn ℂ g (ball 0 1)) (hr : 0 ≤ r)
    (hrR : r < R) (hR : R < 1) :
    circleAverage (fun z => ‖g z‖ ^ 2) 0 r ≤ circleAverage (fun z => ‖g z‖ ^ 2) 0 R := by
  have hR₀ := hr.trans_lt hrR
  have h : ContinuousOn (fun z => ‖g z‖ ^ 2) (ball 0 1) := hg.continuousOn.norm.pow 2
  obtain ⟨hc, he⟩ := poisson_inner hr hrR ((h.mono
    (sphere_subset_closedBall.trans (closedBall_subset_ball hR))).circleIntegrable hR₀.le)
  rw [← he]
  refine circleAverage_mono ((h.mono (sphere_subset_closedBall.trans
    (closedBall_subset_ball (hrR.trans hR)))).circleIntegrable hr) (hc.circleIntegrable hr) ?_
  rw [abs_of_nonneg hr]
  intro z hz
  have hzR := closedBall_subset_ball hrR (sphere_subset_closedBall hz)
  have h₂ : DiffContOnCl ℂ (fun z => g z ^ 2) (ball 0 R) :=
    ((hg.pow 2).mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball hR))).diffContOnCl
  rw [← norm_pow, ← h₂.circleAverage_poissonKernel_smul hzR]
  refine norm_circleAverage_le_circleAverage_norm.trans_eq (circleAverage_congr_sphere ?_)
  rw [abs_of_pos hR₀]
  intro w hw
  simp [Real.norm_eq_abs, abs_of_nonneg (poissonKernel_nonneg hw hzR)]

private theorem polar_slice (u : ℂ → ℝ) (s : ℝ) :
    (∫ t in Ioo (-π) π, s * u (Complex.polarCoord.symm (s, t))) =
      s * (2 * π * circleAverage u 0 s) := by
  have h : ∀ t, Complex.polarCoord.symm (s, t) = circleMap 0 s t := by
    intro t
    simp [circleMap_zero, Complex.exp_mul_I]
  simp_rw [h]
  rw [integral_const_mul, circleAverage_eq_integral_add (-π), smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity : 2 * π ≠ 0),
    intervalIntegral.integral_comp_add_right (fun t => u (circleMap 0 s t)), zero_add,
    show 2 * π + -π = π by ring, intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    setIntegral_congr_set Ioo_ae_eq_Ioc]

private theorem annulus_integral {u : ℂ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hu : ContinuousOn u (ball 0 1)) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc a b}, u z) =
      ∫ s in Icc a b, s * (2 * π * circleAverage u 0 s) := by
  let S := {z : ℂ | ‖z‖ ∈ Icc a b}
  let T := Icc a b ×ˢ Ioo (-π) π
  let v := fun p : ℝ × ℝ => p.1 * u (Complex.polarCoord.symm p)
  have hS : MeasurableSet S := measurable_norm measurableSet_Icc
  have hT : MeasurableSet T := measurableSet_Icc.prod measurableSet_Ioo
  have hsub : T ⊆ polarCoord.target := fun _ hp => ⟨ha.trans_le hp.1.1, hp.2⟩
  have hcont : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hv : IntegrableOn v T := by
    apply IntegrableOn.mono_set _ (Set.prod_mono (Subset.refl _) Ioo_subset_Icc_self)
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine continuous_fst.continuousOn.mul (hu.comp hcont.continuousOn ?_)
    intro p hp
    rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos (ha.trans_le hp.1.1)]
    exact hp.1.2.trans_lt hb
  have he : EqOn (fun p => p.1 • S.indicator u (Complex.polarCoord.symm p))
      (T.indicator v) polarCoord.target := by
    intro p hp
    have h1 : 0 < p.1 := hp.1
    have h2 : p.2 ∈ Ioo (-π) π := hp.2
    simp [indicator, S, T, v, abs_of_pos h1, h2]
  rw [← integral_indicator hS, ← Complex.integral_comp_polarCoord_symm,
    setIntegral_congr_fun polarCoord.open_target.measurableSet he,
    setIntegral_indicator hT, inter_eq_self_of_subset_right hsub]
  refine (setIntegral_prod v (μ := volume) (ν := volume) (s := Icc a b)
    (t := Ioo (-π) π) hv).trans ?_
  simp_rw [v, polar_slice]

private theorem norm_integral {μ : Measure ℂ} (hg : MemLp g 2 μ) :
    (∫ z, ‖g z‖ ^ 2 ∂μ) = (eLpNorm g 2 μ).toReal ^ 2 := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hg.aestronglyMeasurable
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at he
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).aestronglyMeasurable,
    ← ENNReal.toReal_pow, he]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem area_bound (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg' : MemLp g 2 (volume.restrict (ball 0 1))) (hr : 0 ≤ r) (hr' : r < 1) :
    circleAverage (fun z => ‖g z‖ ^ 2) 0 r ≤
      (eLpNorm g 2 (volume.restrict (ball 0 1))).toReal ^ 2 / (1 - r) := by
  let a := (1 + r) / 2
  let b := (7 + r) / 8
  let u := fun z => ‖g z‖ ^ 2
  let M := circleAverage u 0 r
  have ha : r < a := by unfold a; linarith
  have hb : b < 1 := by unfold b; linarith
  have hab : a ≤ b := by unfold a b; linarith
  have hu : ContinuousOn u (ball 0 1) := hg.continuousOn.norm.pow 2
  have hm : 0 ≤ M := circleAverage_nonneg_of_nonneg fun z _ => sq_nonneg _
  have hc : ContinuousOn (circleAverage u 0) (Icc a b) := by
    refine ContinuousOn.circleAverage (s := Icc a b) ?_ (fun s hs => hr.trans (ha.le.trans hs.1))
    exact hu.mono fun z hz => mem_ball_zero_iff.mpr
      (by simpa using (show ‖z - 0‖ < 1 from hz.2.trans_lt hb))
  rw [le_div_iff₀ (sub_pos.mpr hr'), ← norm_integral hg']
  calc
    M * (1 - r) ≤ ∫ _s in Icc a b, π * M := by
      rw [setIntegral_const, volume_real_Icc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]
      have hlen : 1 - r ≤ (b - a) * π := by
        have := mul_le_mul_of_nonneg_left pi_gt_three.le (sub_nonneg.mpr hab)
        unfold a b at *
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hlen hm]
    _ ≤ ∫ s in Icc a b, s * (2 * π * circleAverage u 0 s) := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        ((continuousOn_id.mul (continuousOn_const.mul hc)).integrableOn_compact isCompact_Icc)
        measurableSet_Icc ?_
      intro s hs
      have hM : M ≤ circleAverage u 0 s := mean_mono hg hr (ha.trans_le hs.1) (hs.2.trans_lt hb)
      have hhalf : 1 / 2 ≤ s := le_trans (show 1 / 2 ≤ a by unfold a; linarith) hs.1
      calc
        π * M = (1 / 2) * (2 * π * M) := by ring
        _ ≤ _ := mul_le_mul hhalf (mul_le_mul_of_nonneg_left hM (by positivity))
          (by positivity) (by linarith)
    _ = _ := (annulus_integral (hr.trans_lt ha) hb hu).symm
    _ ≤ _ := setIntegral_mono_set ((memLp_two_iff_integrable_sq_norm
      hg'.aestronglyMeasurable).mp hg') (Eventually.of_forall fun z => sq_nonneg _)
      (Eventually.of_forall fun z hz => mem_ball_zero_iff.mpr (hz.2.trans_lt hb))

/-- For `f` holomorphic on the unit disc with `f 0 = 1`, an area error below one bounds
both the squared error at zero and the angular second moment at every radius `0 ≤ r < 1`,
the latter with a factor `1 / (1 - r)` on the squared area norm. -/
public theorem error_bounds {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (h₀ : f 0 = 1)
    (p : Polynomial ℂ) (he : error f p < 1) :
    ‖p.eval 0 - 1‖ ^ 2 ≤ (error f p).toReal ^ 2 ∧
      ∀ r : ℝ, 0 ≤ r → r < 1 → moment f p r ≤ (error f p).toReal ^ 2 / (1 - r) := by
  let g := fun z => p.eval z * f z - 1
  have hg : DifferentiableOn ℂ g (ball 0 1) :=
    (p.differentiable.differentiableOn.mul hf).sub_const 1
  have hg' : MemLp g 2 (volume.restrict (ball 0 1)) :=
    he.trans ENNReal.one_lt_top
  refine ⟨?_, fun _ hr hr' => area_bound hg hg' hr hr'⟩
  simpa only [circleAverage_zero, g, h₀, mul_one, sub_zero, div_one, error] using
    area_bound hg hg' le_rfl zero_lt_one

end MathlibExt.Analysis.BergmanPlateaux
