/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.CauchyGreen
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# A bounded local Cauchy operator

Integrating on a fixed polar rectangle keeps the operator bounded on the whole plane and
makes it commute with translations. For Banach-valued data supported in the closed disc of
radius two, it agrees near zero with the Cauchy–Green transform after applying any complex
continuous linear form.
-/

noncomputable section

namespace LocalBar

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff BoundedContinuousFunction

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- For maps between complex normed spaces, the antiholomorphic part of the real derivative
at `x` in direction `v`, with the zero convention of `fderiv` at nondifferentiable points. -/
@[expose] public def bar (f : E → V) (v x : E) : V :=
  (1 / 2 : ℂ) • (fderiv ℝ f x v + I • fderiv ℝ f x (I • v))

/-- Translate the argument of a bounded continuous function on the complex plane by `a`. -/
@[expose] public def shift (a : ℂ) (f : ℂ →ᵇ V) : ℂ →ᵇ V :=
  f.compContinuous ⟨fun z => z + a, by fun_prop⟩

private abbrev rect := Ioc (0 : ℝ) 4 ×ˢ Ioo (-Real.pi) Real.pi

private def integrand (f : ℂ →ᵇ V) (z : ℂ) (p : ℝ × ℝ) : V :=
  ((Real.pi : ℂ)⁻¹ * (exp (p.2 * I))⁻¹) • f (z - p.1 * exp (p.2 * I))

private def polar (f : ℂ →ᵇ V) (z : ℂ) : V := ∫ p in rect, integrand f z p

private theorem integrand_int (f : ℂ →ᵇ V) (z : ℂ) : IntegrableOn (integrand f z) rect := by
  have hc : Continuous (integrand f z) := by
    unfold integrand
    simp only [← exp_neg]
    fun_prop
  exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)

private theorem integrand_bound (f : ℂ →ᵇ V) (z : ℂ) (p : ℝ × ℝ) :
    ‖integrand f z p‖ ≤ ‖(Real.pi : ℂ)⁻¹‖ * ‖f‖ := by
  rw [integrand, norm_smul, norm_mul, norm_inv (exp _), norm_exp_ofReal_mul_I, inv_one, mul_one]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

private theorem polar_linear : ∃ K : (ℂ →ᵇ V) →L[ℂ] (ℂ →ᵇ V), ∀ f z, K f z = polar f z := by
  let : IsFiniteMeasure (volume.restrict rect) := isFiniteMeasure_restrict.mpr
    ((Metric.isBounded_Ioc _ _).prod (Metric.isBounded_Ioo _ _)).measure_lt_top.ne
  let C := ‖(Real.pi : ℂ)⁻¹‖ * (volume.restrict rect).real univ
  have hc (f : ℂ →ᵇ V) : Continuous (polar f) := by
    rw [continuous_iff_continuousAt]
    intro z
    refine continuousAt_of_dominated (F := integrand f) (μ := volume.restrict rect)
      (.of_forall fun w => (integrand_int f w).aestronglyMeasurable)
      (.of_forall fun w => ae_of_all _ (integrand_bound f w)) (integrable_const _) ?_
    exact ae_of_all _ fun p => by unfold integrand; fun_prop
  have hb (f : ℂ →ᵇ V) (z : ℂ) : ‖polar f z‖ ≤ C * ‖f‖ := by
    unfold C polar
    rw [mul_right_comm]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ (integrand_bound f z))
  let T : (ℂ →ᵇ V) →ₗ[ℂ] (ℂ →ᵇ V) :=
    { toFun := fun f => .ofNormedAddCommGroup (polar f) (hc f) _ (hb f)
      map_add' := by
        intro f g
        ext z
        change polar (f + g) z = polar f z + polar g z
        unfold polar
        rw [← integral_add (integrand_int f z) (integrand_int g z)]
        simp only [integrand, add_apply, smul_add]
      map_smul' := by
        intro c f
        ext z
        change polar (c • f) z = c • polar f z
        unfold polar
        rw [← integral_smul]
        congr 1 with p
        exact smul_comm _ c _ }
  exact ⟨T.mkContinuous C (fun f => BoundedContinuousFunction.norm_le_of_nonempty.mpr (hb f)),
    fun _ _ => rfl⟩

/-- The radius-four polar Cauchy integral, as a bounded complex-linear operator on bounded
continuous functions from the plane to a complex normed space, with Mathlib's Bochner
integral convention for incomplete spaces. -/
public def cauchy : (ℂ →ᵇ V) →L[ℂ] (ℂ →ᵇ V) := Classical.choose polar_linear

/-- The bounded Cauchy operator commutes with translations. -/
public theorem cauchy_shift (a : ℂ) (f : ℂ →ᵇ V) :
    cauchy (shift a f) = shift a (cauchy f) := by
  ext z
  change cauchy (shift a f) z = cauchy f (z + a)
  have hk : ∀ (g : ℂ →ᵇ V) w, cauchy g w = polar g w := Classical.choose_spec polar_linear
  rw [hk, hk]
  unfold polar
  congr 1 with p
  simp only [integrand, shift, BoundedContinuousFunction.compContinuous_apply,
    ContinuousMap.coe_mk, sub_add_eq_add_sub]

variable [CompleteSpace V]

private theorem polar_dual (f : ℂ →ᵇ V) (hs : ∀ z : ℂ, 2 < ‖z‖ → f z = 0)
    (l : V →L[ℂ] ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    l (polar f z) = cauchyGreenTransform (fun w => l (f w)) z := by
  rw [polar, ← l.integral_comp_comm (integrand_int f z), cauchyGreenTransform_apply,
    ← Complex.integral_comp_polarCoord_symm]
  change _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    p.1 • ((Real.pi : ℂ)⁻¹ * (Complex.polarCoord.symm p)⁻¹ * l (f (z - Complex.polarCoord.symm p)))
  have hp (p : ℝ × ℝ) : Complex.polarCoord.symm p = p.1 * exp (p.2 * I) := by
    simp [Complex.polarCoord_symm_apply, exp_mul_I]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioo) (s := rect)
    (fun _ h => ⟨h.1.1, h.2⟩)]
  · refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo) ?_
    intro p h
    have hh : (p.1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr h.1.1.ne'
    simp only [hp, real_smul, integrand, map_smul, smul_eq_mul]
    field_simp
  · intro p h
    have h4 : 4 < p.1 := lt_of_not_ge fun h' => h.2 ⟨⟨h.1.1, h'⟩, h.1.2⟩
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [hp, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos h.1.1]
    have hfar : 2 < ‖z - Complex.polarCoord.symm p‖ := by
      linarith [norm_sub_norm_le (Complex.polarCoord.symm p) z,
        norm_sub_rev (Complex.polarCoord.symm p) z]
    rw [hs _ hfar, map_zero, mul_zero, smul_zero]

/-- For a bounded continuous function on the plane with values in a complex Banach space,
assume it is real smooth and vanishes outside the closed disc of radius two. If its bounded
Cauchy integral is real differentiable at zero, the bar derivative there equals the original
value at zero, by `Complex.barDeriv_cauchyGreenTransform` applied through linear forms. -/
public theorem bar_cauchy (f : ℂ →ᵇ V) (hf : ContDiff ℝ ∞ (⇑f))
    (hs : ∀ z : ℂ, 2 < ‖z‖ → f z = 0) (hd : DifferentiableAt ℝ (⇑(cauchy f)) 0) :
    bar (⇑(cauchy f)) 1 0 = f 0 := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro l
  have hc : HasCompactSupport (⇑f) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 2)
    intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (le_of_not_gt fun h => hz (hs z h) : ‖z‖ ≤ 2)
  have ht : (⇑l ∘ ⇑(cauchy f)) =ᶠ[𝓝 0] cauchyGreenTransform (⇑l ∘ ⇑f) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
    have hk : cauchy f z = polar f z := Classical.choose_spec polar_linear f z
    rw [Function.comp_apply, hk]
    exact polar_dual f hs l (by simpa using hz)
  have h := barDeriv_cauchyGreenTransform (hc.comp_left (map_zero l))
    ((l.restrictScalars ℝ).contDiff.comp (hf.of_le (by simp))) 0
  have hd' := (l.restrictScalars ℝ).hasFDerivAt.comp 0 hd.hasFDerivAt
  unfold MathlibExt.Analysis.Complex.HartogsWanted.barDeriv at h
  rw [← ht.fderiv_eq (𝕜 := ℝ)] at h
  erw [hd'.fderiv] at h
  simpa [bar, one_div, mul_add] using h

end LocalBar
