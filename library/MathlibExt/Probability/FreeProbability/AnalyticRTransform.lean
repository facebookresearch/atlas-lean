/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Measure.ResolventTransform
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Voiculescu's analytic R-transform

We invert the Cauchy transform in the coordinate `t = z⁻¹` at infinity. The resulting inverse
`h` at zero has linear term `w`, so the reciprocal of its divided difference has constant term
one. Taking one more divided difference removes the pole of `1 / h`.
-/

noncomputable section

open Bornology Filter MeasureTheory
open scoped Asymptotics Topology

namespace WantedExt.Probability.FreeProbability

private lemma norm_cauchyKernel_sub_inv_le {B : ℝ} {z x : ℂ} (hx : ‖x‖ ≤ B)
    (hz : 2 * B < ‖z‖) : ‖(z - x)⁻¹ - z⁻¹‖ ≤ 2 * B * ‖z‖⁻¹ ^ 2 := by
  have hz₀ : 0 < ‖z‖ := by linarith [norm_nonneg x]
  have hzx : ‖z‖ / 2 ≤ ‖z - x‖ := by linarith [norm_sub_norm_le z x]
  have hzx₀ := lt_of_lt_of_le (half_pos hz₀) hzx
  rw [inv_sub_inv' (norm_pos_iff.mp hzx₀) (norm_pos_iff.mp hz₀), sub_sub_cancel,
    norm_mul, norm_mul, norm_inv, norm_inv]
  calc
    _ ≤ (‖z‖ / 2)⁻¹ * B * ‖z‖⁻¹ := by gcongr
    _ = _ := by rw [inv_div, div_eq_mul_inv]; ring

private lemma cauchy_isBigO (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hc : IsCompact μ.support) :
    (fun z : ℂ => -resolventTransform μ z - z⁻¹) =O[cobounded ℂ] (fun z => ‖z‖⁻¹ ^ 2) := by
  obtain ⟨B, -, hB⟩ := hc.isBounded.exists_pos_norm_le
  have hoff : (Complex.ofReal '' μ.support)ᶜ ∈ cobounded ℂ :=
    (hc.image Complex.continuous_ofReal).isBounded
  refine Asymptotics.isBigO_iff.mpr ⟨2 * B, ?_⟩
  filter_upwards [hoff, tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (2 * B))]
    with z hz hzB
  have hi : Integrable (fun x => -resolvent z x) μ := (integrable_resolvent hz).neg
  have heq : -resolventTransform μ z - z⁻¹ = ∫ x, -resolvent z x - z⁻¹ ∂μ := by
    rw [integral_sub hi (integrable_const _), integral_neg, integral_const, probReal_univ,
      one_smul, resolventTransform_apply]
  have hb : ∀ᵐ x ∂μ, ‖-resolvent z x - z⁻¹‖ ≤ 2 * B * ‖z‖⁻¹ ^ 2 := by
    filter_upwards [Measure.support_mem_ae] with x hx
    rw [resolvent, Ring.inverse_eq_inv', ← inv_neg, neg_sub]
    exact norm_cauchyKernel_sub_inv_le (by simpa using hB x hx) hzB
  rw [heq, Real.norm_of_nonneg (by positivity)]
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb

-- In the reciprocal coordinate, the expansion supplies the missing derivative at zero.
private lemma analyticAt_reciprocalCoord {G F : ℂ → ℂ} (h₀ : F 0 = 0)
    (hF : ∀ t ≠ 0, F t = G t⁻¹)
    (hO : (fun z => G z - z⁻¹) =O[cobounded ℂ] (fun z => ‖z‖⁻¹ ^ 2))
    (hd : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ G z) :
    AnalyticAt ℂ F 0 ∧ HasDerivAt F 1 0 := by
  have hO' : (fun t => F t - t) =O[𝓝 0] (fun t => ‖t‖ ^ 2) := by
    obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp (hO.comp_tendsto tendsto_inv₀_nhdsNE_zero)
    refine Asymptotics.isBigO_iff.mpr ⟨c, ?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp hc] with t ht
    by_cases ht₀ : t = 0
    · simp [ht₀, h₀]
    simpa only [Function.comp_apply, norm_inv, inv_inv, hF t ht₀] using ht ht₀
  have hD : HasDerivAt F 1 0 := by
    simp only [hasDerivAt_iff_isLittleO, h₀, sub_zero, smul_eq_mul, mul_one]
    exact hO'.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id (by decide))
  refine ⟨Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_, hD⟩
  filter_upwards [eventually_nhdsWithin_iff.mp (tendsto_inv₀_nhdsNE_zero.eventually hd)] with t ht
  by_cases ht₀ : t = 0
  · subst t; exact hD.differentiableAt
  refine ((ht ht₀).comp t (differentiableAt_inv ht₀)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds ht₀] with x hx using hF x hx

-- Transport the inverse laws to the exterior of a disk and the punctured disk.
private lemma inverse_at_infinity {G F h : ℂ → ℂ} (h₀ : F 0 = 0)
    (hF : ∀ t ≠ 0, F t = G t⁻¹) (hdF : HasDerivAt F 1 0)
    (hh : AnalyticAt ℂ h 0) (hdh : HasDerivAt h 1 0)
    (hl : ∀ᶠ t in 𝓝 0, h (F t) = t) (hr : ∀ᶠ w in 𝓝 0, F (h w) = w) :
    let K := fun w => (h w)⁻¹
    Tendsto G (cobounded ℂ) (𝓝[≠] 0) ∧ (∀ᶠ z in cobounded ℂ, K (G z) = z) ∧
    Tendsto K (𝓝[≠] 0) (cobounded ℂ) ∧
      ∀ᶠ w in 𝓝[≠] 0, G (K w) = w ∧ DifferentiableAt ℂ K w := by
  have hh₀ : h 0 = 0 := by simpa only [h₀] using hl.self_of_nhds
  have htF : Tendsto F (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa only [h₀] using hdF.tendsto_nhdsNE one_ne_zero
  have hth : Tendsto h (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa only [hh₀] using hdh.tendsto_nhdsNE one_ne_zero
  have heq : F ∘ Inv.inv =ᶠ[cobounded ℂ] G := by
    filter_upwards [eventually_ne_cobounded 0] with z hz
    rw [Function.comp_apply, hF _ (inv_ne_zero hz), inv_inv]
  refine ⟨(htF.comp tendsto_inv₀_cobounded').congr' heq, ?_,
    tendsto_inv₀_nhdsNE_zero.comp hth, ?_⟩
  · filter_upwards [heq, tendsto_inv₀_cobounded.eventually hl] with z hz hleft
    rw [← hz, Function.comp_apply, hleft, inv_inv]
  · filter_upwards [hth.eventually self_mem_nhdsWithin, hr.filter_mono nhdsWithin_le_nhds,
      hh.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with w hw hright ha
    exact ⟨(hF _ hw).symm.trans hright, ha.differentiableAt.inv hw⟩

private lemma regularPart_eq {h : ℂ → ℂ} (h₀ : h 0 = 0) (hd : deriv h 0 = 1)
    {w : ℂ} (hw : w ≠ 0) : dslope (dslope h 0)⁻¹ 0 w = (h w)⁻¹ - w⁻¹ := by
  rw [dslope_of_ne _ hw, slope_def_field, Pi.inv_apply, dslope_of_ne _ hw,
    slope_def_field, Pi.inv_apply, dslope_same, hd, h₀, inv_one, sub_zero, sub_zero, inv_div,
    sub_div, div_right_comm, div_self hw, one_div, one_div]

/-- **Voiculescu's analytic R-transform.** Let `μ` be a compactly supported probability measure on
`ℝ`. Off the real support embedded in `ℂ`, the Cauchy transform `G(z)` is the integral of
`(z - x)⁻¹`, i.e. the negative of the Stieltjes transform in the convention
`MeasureTheory.resolventTransform`. Its normalization is `G(z) = z⁻¹ + O(‖z‖⁻²)` at infinity.

An open set `U` off the support contains all sufficiently large `z`. On `U`, `G` is holomorphic
and has a holomorphic two-sided inverse `K` on a punctured disk about zero. The R-transform is
`K(w) - w⁻¹` there and extends analytically across zero. The result is a representative of that
analytic germ, with no value specified away from the disk. `_hcompact` specifies the domain of
this definition; its proof is not needed in the type of the inverse relation.

Source: Voiculescu (1986) and Voiculescu–Bercovici (1992), as presented by R. Speicher,
*Free Probability Theory* (lecture notes), arXiv:1908.08125v2, Theorem 4.12(1) and
Definition 4.13. G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random
Matrices*, authors' manuscript, Eq. (5.3.24), uses the same Cauchy sign; Definition 5.3.22
and Lemma 5.3.24 give the identity for formal series, not the analytic extension.
<https://doi.org/10.1017/CBO9780511801334> -/
public def analyticRTransform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (_hcompact : IsCompact μ.support) :
    { R : ℂ → ℂ //
      let G : ℂ → ℂ := fun z => -resolventTransform μ z
      ((fun z => G z - z⁻¹) =O[Bornology.cobounded ℂ] (fun z => ‖z‖⁻¹ ^ 2)) ∧
      ∃ (ρ δ : ℝ) (U : Set ℂ) (K : ℂ → ℂ),
        let D := Metric.ball (0 : ℂ) δ
        let D₀ := D \ {0}
        0 < ρ ∧ 0 < δ ∧ IsOpen U ∧ {z | ρ < ‖z‖} ⊆ U ∧
          U ⊆ (Complex.ofReal '' μ.support)ᶜ ∧ DifferentiableOn ℂ G U ∧
          Set.MapsTo G U D₀ ∧ Set.MapsTo K D₀ U ∧ Set.InvOn K G U D₀ ∧
          DifferentiableOn ℂ K D₀ ∧ AnalyticOnNhd ℂ R D ∧
          Set.EqOn R (fun w => K w - w⁻¹) D₀ } := by
  classical
  let G : ℂ → ℂ := fun z => -resolventTransform μ z
  let F : ℂ → ℂ := fun t => if t = 0 then 0 else G t⁻¹
  have h₀ : F 0 = 0 := ite_eq_left rfl
  have hF : ∀ t ≠ 0, F t = G t⁻¹ := fun _ ht => ite_eq_right ht
  have hoff : (Complex.ofReal '' μ.support)ᶜ ∈ cobounded ℂ :=
    (_hcompact.image Complex.continuous_ofReal).isBounded
  have hd : ∀ z ∈ (Complex.ofReal '' μ.support)ᶜ, DifferentiableAt ℂ G z :=
    fun z hz => (hasDerivAt_resolventTransform z (μ := μ) hz).differentiableAt.neg
  have hO := cauchy_isBigO μ _hcompact
  have hcoord := analyticAt_reciprocalCoord h₀ hF hO (eventually_of_mem hoff hd)
  have hne : deriv F 0 ≠ 0 := by rw [hcoord.2.deriv]; exact one_ne_zero
  let h := hcoord.1.hasStrictDerivAt.localInverse F (deriv F 0) 0 hne
  have hl : ∀ᶠ t in 𝓝 0, h (F t) = t := hcoord.1.hasStrictDerivAt.eventually_left_inverse hne
  have hr : ∀ᶠ w in 𝓝 0, F (h w) = w := by
    simpa only [h₀] using hcoord.1.hasStrictDerivAt.eventually_right_inverse hne
  have hh : AnalyticAt ℂ h 0 := by simpa only [h₀] using hcoord.1.analyticAt_localInverse hne
  have hdh : HasDerivAt h 1 0 := by
    have hi : HasDerivAt h (deriv F 0)⁻¹ (F 0) :=
      (hcoord.1.hasStrictDerivAt.to_localInverse hne).hasDerivAt
    simpa only [h₀, hcoord.2.deriv, inv_one] using hi
  let K := fun w => (h w)⁻¹
  let R := dslope (dslope h 0)⁻¹ 0
  have hR : AnalyticAt ℂ R 0 :=
    ((hh.dslope 0).inv (by rw [dslope_same, hdh.deriv]; exact one_ne_zero)).dslope 0
  refine ⟨R, hO, ?_⟩
  obtain ⟨htG, hleft, htK, hright⟩ := inverse_at_infinity h₀ hF hcoord.2 hh hdh hl hr
  -- First restrict to an exterior region with a left inverse, then shrink the target disk.
  obtain ⟨A, -, hA⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    ((eventually_mem_set.mpr hoff).and hleft)
  let V := {z : ℂ | A < ‖z‖}
  have hAV : ∀ z ∈ V, z ∈ (Complex.ofReal '' μ.support)ᶜ ∧ K (G z) = z := by
    intro z hz
    exact hA (show A ≤ ‖z‖ from le_of_lt hz)
  have hV : DifferentiableOn ℂ G V := fun z hz => (hd z (hAV z hz).1).differentiableWithinAt
  have hKV : ∀ᶠ w in 𝓝[≠] (0 : ℂ), K w ∈ V :=
    htK.eventually (tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop A))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hR.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp (hKV.and hright)))
  let D₀ := Metric.ball (0 : ℂ) δ \ {0}
  let U := V ∩ G ⁻¹' D₀
  have hD₀ : D₀ ∈ 𝓝[≠] (0 : ℂ) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)) self_mem_nhdsWithin
  have hU : U ∈ cobounded ℂ :=
    inter_mem (tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop A)) (htG hD₀)
  obtain ⟨B, -, hB⟩ := hasBasis_cobounded_norm.mem_iff.mp hU
  refine ⟨max 1 B, δ, U, K, lt_max_of_lt_left zero_lt_one, hδ,
    hV.continuousOn.isOpen_inter_preimage (isOpen_lt continuous_const continuous_norm)
      (Metric.isOpen_ball.sdiff isClosed_singleton),
    fun z hz => hB (show B ≤ ‖z‖ from (le_max_right 1 B).trans (le_of_lt hz)),
    fun z hz => (hAV z hz.1).1, hV.mono Set.inter_subset_left, fun _ hz => hz.2, ?_,
    ⟨fun z hz => (hAV z hz.1).2, ?_⟩, ?_, fun w hw => (hball w hw).1, ?_⟩
  · intro w hw
    obtain ⟨hv, he, -⟩ := (hball w hw.1).2 hw.2
    exact ⟨hv, show G (K w) ∈ D₀ from he.symm ▸ hw⟩
  · exact fun w hw => ((hball w hw.1).2 hw.2).2.1
  · exact fun w hw => ((hball w hw.1).2 hw.2).2.2.differentiableWithinAt
  · have hh₀ : h 0 = 0 := by simpa only [h₀] using hl.self_of_nhds
    exact fun _ hw => regularPart_eq hh₀ hdh.deriv hw.2

end WantedExt.Probability.FreeProbability
