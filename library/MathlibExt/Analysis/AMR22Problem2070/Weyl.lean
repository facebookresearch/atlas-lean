/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.CauchyGreen
import MathlibExt.Analysis.Complex.SeveralVariables.CauchyGreenParam
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weakly holomorphic functions

Test against a cut-off Cauchy–Green transform. On the smaller disc the resulting formula
represents the original function by an integral with the singularities outside that disc.
-/

@[expose] public section

namespace MathlibExt.Analysis.ConformalWelding

open _root_.Complex Filter MeasureTheory Set Topology Metric
open scoped ContDiff
open MathlibExt.Analysis.Complex.HartogsWanted

variable {c : ℂ} {r : ℝ} {w g : ℂ → ℂ}

private lemma separation (hw : ∀ t ∈ ball c (2 * r), w t = 0) {t z : ℂ}
    (ht : w t ≠ 0) (hz : z ∈ ball c r) : r ≤ ‖z - t‖ := by
  have h : 2 * r ≤ dist t c := le_of_not_gt fun h => ht (hw t h)
  rw [← dist_eq_norm, dist_comm]
  linarith [dist_triangle t z c, mem_ball.mp hz]

private lemma kernel_diff (hr : 0 < r) (hi : Integrable w volume)
    (hw : ∀ t ∈ ball c (2 * r), w t = 0) :
    DifferentiableOn ℂ (cauchyGreenTransform w) (ball c r) := by
  let K (z t : ℂ) := w t / (z - t)
  let K' (z t : ℂ) := -w t / (z - t) ^ 2
  have hK (z : ℂ) : AEStronglyMeasurable (K z) volume := by
    unfold K
    simp only [div_eq_mul_inv]
    exact hi.aestronglyMeasurable.mul (measurable_const.sub measurable_id).inv.aestronglyMeasurable
  have hK' (z : ℂ) : AEStronglyMeasurable (K' z) volume := by
    unfold K'
    simp only [div_eq_mul_inv]
    exact hi.neg.aestronglyMeasurable.mul
      ((measurable_const.sub measurable_id).pow_const 2).inv.aestronglyMeasurable
  intro z hz
  have hiK : Integrable (K z) volume := by
    refine (hi.norm.div_const r).mono' (hK z) (ae_of_all _ fun t => ?_)
    by_cases ht : w t = 0
    · simp [K, ht]
    unfold K
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hr (separation hw ht hz)
  have hd : ∀ᵐ t ∂volume, ∀ x ∈ ball c r, HasDerivAt (K · t) (K' x t) x := by
    refine ae_of_all _ fun t x hx => ?_
    by_cases ht : w t = 0
    · simp only [K, K', ht, neg_zero, zero_div]
      exact hasDerivAt_const _ _
    have hne := norm_pos_iff.mp (hr.trans_le (separation hw ht hx))
    have hd := (hasDerivAt_const x (w t)).div ((hasDerivAt_id' x).sub_const t) hne
    simp only [zero_mul, mul_one, zero_sub] at hd
    exact hd
  have hb : ∀ᵐ t ∂volume, ∀ x ∈ ball c r, ‖K' x t‖ ≤ ‖w t‖ / r ^ 2 := by
    refine ae_of_all _ fun t x hx => ?_
    by_cases ht : w t = 0
    · simp [K', ht]
    unfold K'
    rw [norm_div, norm_neg, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hr)
      (pow_le_pow_left₀ hr.le (separation hw ht hx) _)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_ball.mem_nhds hz)
    (Eventually.of_forall hK) hiK (hK' z) hb (hi.norm.div_const (r ^ 2)) hd
  simp_rw [show cauchyGreenTransform w =
    fun x => (Real.pi : ℂ)⁻¹ * ∫ t, K x t from funext (cauchyGreenTransform_apply' w)]
  exact (h.2.const_mul _).differentiableAt.differentiableWithinAt

private lemma transpose_kernel (hr : 0 < r) (hi : Integrable w volume)
    (hw : ∀ t ∈ ball c (2 * r), w t = 0) (hg : Integrable g volume)
    (hs : tsupport g ⊆ ball c r) :
    (∫ t, w t * cauchyGreenTransform g t) = -(∫ z, g z * cauchyGreenTransform w z) := by
  let K (t z : ℂ) := w t * g z / (t - z)
  have hk : Integrable (Function.uncurry K) (volume.prod volume) := by
    refine ((hi.norm.mul_prod hg.norm).div_const r).mono' ?_ (ae_of_all _ fun p => ?_)
    · simp only [K, div_eq_mul_inv]
      exact (hi.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd).mul
        (measurable_fst.sub measurable_snd).inv.aestronglyMeasurable
    rcases p with ⟨t, z⟩
    by_cases ht : w t = 0
    · simp [K, ht]
    by_cases hz : g z = 0
    · simp [K, hz]
    change ‖w t * g z / (t - z)‖ ≤ ‖w t‖ * ‖g z‖ / r
    rw [norm_div, norm_mul, norm_sub_rev]
    exact div_le_div_of_nonneg_left (by positivity) hr (separation hw ht (hs (subset_closure hz)))
  simp_rw [cauchyGreenTransform_apply', mul_left_comm _ (Real.pi : ℂ)⁻¹, integral_const_mul]
  have h₁ (t : ℂ) : w t * (∫ z, g z / (t - z)) = ∫ z, K t z := by
    rw [← integral_const_mul]
    simp only [K, mul_div_assoc]
  have h₂ (z : ℂ) : g z * (∫ t, w t / (z - t)) = -(∫ t, K t z) := by
    rw [← integral_const_mul, ← integral_neg]
    congr 1 with t
    unfold K
    rw [← mul_div_assoc, mul_comm (g z), ← neg_div_neg_eq, neg_sub, neg_div]
  simp_rw [h₁, h₂, integral_neg, mul_neg, neg_neg]
  rw [integral_integral_swap hk]

private lemma bar_support (u : ℂ → ℂ) : tsupport (barDeriv u) ⊆ tsupport u := by
  let d (l : ℂ →L[ℝ] ℂ) := (2 : ℂ)⁻¹ * (l 1 + I * l I)
  exact (tsupport_comp_subset (g := d) (by simp [d]) (fderiv ℝ u)).trans
    (tsupport_fderiv_subset ℝ)

private lemma times_compact {f u : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : LocallyIntegrableOn f U volume) (hu : Continuous u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ U) : Integrable (fun z => f z * u z) volume := by
  have hl := hf.mul_continuousOn hu.continuousOn hU.isLocallyClosed
  apply ((hl.mono_set hs).integrableOn_isCompact hc).integrable_of_forall_notMem_eq_zero
  intro z hz
  rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

private lemma local_rep {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : LocallyIntegrableOn f U volume)
    (h : ∀ g : ℂ → ℂ, ContDiff ℝ 2 g → HasCompactSupport g → tsupport g ⊆ U →
      (∫ z in U, f z * barDeriv g z) = 0) (hc : c ∈ U) :
    ∃ V : Set ℂ, c ∈ V ∧ V ⊆ U ∧ IsOpen V ∧ ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F V ∧ F =ᵐ[volume.restrict V] f := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hc)
  let r := R / 3
  have hr : 0 < r := by unfold r; positivity
  let b : ContDiffBump c := ⟨2 * r, R, by positivity, by unfold r; linarith⟩
  let χ : ℂ → ℂ := ofRealCLM ∘ b
  have hχ : ContDiff ℝ 2 χ := ofRealCLM.contDiff.comp b.contDiff
  have hχs : tsupport χ ⊆ closedBall c R :=
    (tsupport_comp_subset (g := ofRealCLM) (map_zero _) b).trans b.tsupport_eq.subset
  have hχc : HasCompactSupport χ := b.hasCompactSupport.comp_left (map_zero ofRealCLM)
  have hχ₁ (z : ℂ) (hz : z ∈ ball c (2 * r)) : χ =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball hz] with t ht
    simp [χ, ht]
  let w (t : ℂ) := f t * barDeriv χ t
  have hw : ∀ t ∈ ball c (2 * r), w t = 0 := by
    intro t ht
    have dd := (hχ₁ t ht).barDerivAlong_eq 1
    rw [barDerivAlong_one, barDerivAlong_one,
      barDeriv_eq_zero_of_differentiableAt (differentiableAt_const _)] at dd
    simp only [w, dd, mul_zero]
  have hcbar : HasCompactSupport (barDeriv χ) :=
    (show IsCompact (tsupport χ) from hχc).of_isClosed_subset (isClosed_tsupport _) (bar_support χ)
  have hbar : Continuous (barDeriv χ) := by
    have hd := hχ.continuous_fderiv (by decide)
    exact continuous_const.mul ((hd.clm_apply continuous_const).add
      (continuous_const.mul (hd.clm_apply continuous_const)))
  have hi : Integrable w volume :=
    times_compact hU hf hbar hcbar ((bar_support χ).trans (hχs.trans hRU))
  have hv : ball c r ⊆ U := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by unfold r; linarith : r ≤ R))).trans hRU
  have hd := kernel_diff hr hi hw
  refine ⟨ball c r, mem_ball_self hr, hv, isOpen_ball, cauchyGreenTransform w, hd, ?_⟩
  have hloc := (hf.mono_set hv).sub (hd.continuousOn.locallyIntegrableOn measurableSet_ball)
  suffices ∀ᵐ z ∂volume, z ∈ ball c r → (f - cauchyGreenTransform w) z = 0 by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mpr this] with z hz
    exact (sub_eq_zero.mp hz).symm
  apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
  intro a ha hac has
  let g : ℂ → ℂ := ofRealCLM ∘ a
  have hg : ContDiff ℝ 2 g := ofRealCLM.contDiff.comp (ha.of_le (by simp))
  have hgc : HasCompactSupport g := hac.comp_left (map_zero ofRealCLM)
  have hgs : tsupport g ⊆ ball c r :=
    (tsupport_comp_subset (g := ofRealCLM) (map_zero _) a).trans has
  have hT : ContDiff ℝ 2 (cauchyGreenTransform g) :=
    contDiff_cauchyGreenTransform (n := 2) hgc hg
  have ht : tsupport (χ * cauchyGreenTransform g) ⊆ U :=
    tsupport_mul_subset_left.trans (hχs.trans hRU)
  have he := h (χ * cauchyGreenTransform g) (hχ.mul hT) hχc.mul_right ht
  have hzero (x : ℂ) (hx : x ∉ U) : f x * barDeriv (χ * cauchyGreenTransform g) x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (f := barDeriv (χ * cauchyGreenTransform g))
      (x := x) (fun hm => hx (ht (bar_support _ hm))), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero] at he
  have e (z : ℂ) : f z * barDeriv (χ * cauchyGreenTransform g) z =
      f z * g z + w z * cauchyGreenTransform g z := by
    have hprod := barDerivAlong_fun_mul (hχ.differentiable (by decide) z)
      (hT.differentiable (by decide) z) 1
    simp only [barDerivAlong_one, barDeriv_cauchyGreenTransform hgc (hg.of_le (by decide))] at hprod
    have heq : χ z * g z = g z := by
      by_cases hz : g z = 0
      · simp [hz]
      have hsub : z ∈ ball c (2 * r) := ball_subset_ball (by linarith : r ≤ 2 * r)
        (hgs (subset_closure hz))
      rw [(hχ₁ z hsub).self_of_nhds, one_mul]
    change f z * barDeriv (fun y => χ y * cauchyGreenTransform g y) z = _
    rw [hprod, heq]
    unfold w
    ring
  have hfg := times_compact hU hf hg.continuous hgc (hgs.trans hv)
  have hwT : Integrable (fun z => w z * cauchyGreenTransform g z) volume := by
    have hmul := hbar.mul hT.continuous
    have hm := times_compact hU hf hmul hcbar.mul_right
      (tsupport_mul_subset_left.trans ((bar_support χ).trans (hχs.trans hRU)))
    simpa only [w, mul_assoc, Pi.mul_apply] using hm
  simp_rw [e] at he
  rw [integral_add hfg hwT, transpose_kernel hr hi hw
    (hg.continuous.integrable_of_hasCompactSupport hgc) hgs] at he
  have hTg := times_compact isOpen_ball (hd.continuousOn.locallyIntegrableOn measurableSet_ball)
    hg.continuous hgc hgs
  have e' (z : ℂ) : a z • (f - cauchyGreenTransform w) z =
      f z * g z - cauchyGreenTransform w z * g z := by
    rw [real_smul, Pi.sub_apply, mul_sub]
    change g z * f z - g z * cauchyGreenTransform w z = _
    ring
  simp_rw [e']
  rw [integral_sub hfg hTg, sub_eq_add_neg]
  simpa only [mul_comm (g _)] using he

/-- On an open subset of the plane a locally integrable complex function annihilating the
`∂̄` derivatives of compactly supported `C²` tests agrees almost everywhere with a holomorphic
function. The test supports must lie in the open set. -/
theorem holomorphic_of_weak {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : LocallyIntegrableOn f U volume)
    (h : ∀ g : ℂ → ℂ, ContDiff ℝ 2 g → HasCompactSupport g → tsupport g ⊆ U →
      (∫ z in U, f z * barDeriv g z) = 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ F =ᵐ[volume.restrict U] f := by
  classical
  choose V hv hs ho G hd ha using fun c : U => local_rep hU hf h c.property
  let F (z : ℂ) := if hz : z ∈ U then G ⟨z, hz⟩ z else 0
  have he (c : U) : EqOn F (G c) (V c) := by
    intro z hz
    let d : U := ⟨z, hs c hz⟩
    have hae : G d =ᵐ[volume.restrict (V d ∩ V c)] G c :=
      (show G d =ᵐ[volume.restrict (V d ∩ V c)] f from
        ae_restrict_of_ae_restrict_of_subset inter_subset_left (ha d)).trans
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (ha c).symm)
    have hh := Measure.eqOn_of_ae_eq hae ((hd d).continuousOn.mono inter_subset_left)
      ((hd c).continuousOn.mono inter_subset_right) (by
        rw [((ho d).inter (ho c)).interior_eq]; exact subset_closure)
    unfold F
    rw [dite_eq_left (hs c hz)]
    exact hh ⟨hv d, hz⟩
  refine ⟨F, ?_, ?_⟩
  · intro z hz
    let c : U := ⟨z, hz⟩
    have hn : V c ∈ 𝓝 z := (ho c).mem_nhds (hv c)
    exact (((hd c).differentiableAt hn).congr_of_eventuallyEq
      (eventuallyEq_of_mem hn (he c))).differentiableWithinAt
  · obtain ⟨T, hT, ht⟩ := TopologicalSpace.isOpen_iUnion_countable V ho
    have hu : (⋃ c ∈ T, V c) = U := ht.trans (Subset.antisymm (iUnion_subset hs)
      (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hv ⟨z, hz⟩⟩))
    rw [← hu, ae_eq_restrict_biUnion_iff V hT]
    intro c _
    filter_upwards [ae_restrict_mem (ho c).measurableSet, ha c] with z hz hz'
    exact (he c hz).trans hz'

end MathlibExt.Analysis.ConformalWelding
