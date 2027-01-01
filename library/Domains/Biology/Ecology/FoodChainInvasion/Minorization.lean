/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.FoodChainInvasion.Persistence
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Hausdorff
import MathlibExt.MeasureTheory.Measure.PiWithDensity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A common component of the log transitions

Split off an independent Gaussian endpoint on a short final interval. Conditional on
the centered path, the endpoint map is an invertible affine map plus a perturbation
whose Lipschitz constant tends to zero with the length of the interval. A fixed point
argument gives coverage, and a Hausdorff measure estimate turns it into a lower bound.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams

open Set Filter Topology ProbabilityTheory MeasureTheory Real Metric
open scoped NNReal ENNReal ProbabilityTheory

variable {p : FoodChainParams} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h L : ℝ≥0} {Z R M : ℝ}

private def bridge (h : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun s => w s - ((min s h : ℝ≥0) : ℝ) / h * w h, by fun_prop⟩

private def pin (h : ℝ≥0) (w : p.Paths) (e : State p) : p.Paths :=
  fun i => ⟨fun s => w i s + ((min s h : ℝ≥0) : ℝ) / h * e i, by fun_prop⟩

private def gaussianVec (p : FoodChainParams) (h : ℝ≥0) : Measure (State p) :=
  Measure.pi fun _ => gaussianReal 0 h

private instance gaussianVec_prob (p : FoodChainParams) (h : ℝ≥0) :
    IsProbabilityMeasure (p.gaussianVec h) := by unfold gaussianVec; infer_instance

private lemma bridge_indep [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hh : 0 < h) :
    IndepFun (fun ω s => B s ω - ((min s h : ℝ≥0) : ℝ) / h * B h ω) (B h) P := by
  let X (s : ℝ≥0) (ω : Ω) := B s ω - ((min s h : ℝ≥0) : ℝ) / h * B h ω
  let Y (_ : Unit) := B h
  have hgauss : IsGaussianProcess (Sum.elim X Y) P := by
    apply hB.isGaussianProcess.of_isGaussianProcess
    rintro (s | ⟨⟩)
    · let c := ((min s h : ℝ≥0) : ℝ) / h
      refine ⟨{s, h}, ?_, ?_⟩
      · exact { toFun := fun x => x ⟨s, by simp⟩ - c * x ⟨h, by simp⟩
                map_add' := by intro x y; simp; ring
                map_smul' := by intro a x; simp; ring }
      · intro ω; rfl
    · exact ⟨{h}, {
        toFun := fun x => x ⟨h, by simp⟩
        map_add' := by intros; simp
        map_smul' := by intros; simp }, fun _ => rfl⟩
  have hi : IndepFun (fun ω s => X s ω) (fun ω t => Y t ω) P := by
    apply hgauss.indepFun_of_covariance_eq_zero
    · exact fun s => (hB.aemeasurable s).sub (aemeasurable_const.mul (hB.aemeasurable h))
    · exact fun _ => hB.aemeasurable _
    intro s _
    have hm t := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    unfold X Y
    rw [covariance_fun_sub_left (hm s) ((hm h).const_mul _) (hm h),
      covariance_const_mul_left, hB.covariance_eval, hB.covariance_eval,
      min_self, div_mul_cancel₀ _ (show (h : ℝ) ≠ 0 from (show (0 : ℝ) < h from hh).ne'), sub_self]
  exact hi.comp measurable_id (measurable_pi_apply ())

private lemma bridge_meas (h : ℝ≥0) : Measurable (bridge h) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  exact (ContinuousMap.measurable_eval s).sub
    (measurable_const.mul (ContinuousMap.measurable_eval h))

private lemma pin_meas (p : FoodChainParams) (h : ℝ≥0) :
    Measurable (fun x : p.Paths × State p => pin h x.1 x.2) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  exact ((ContinuousMap.measurable_eval s).comp ((measurable_pi_apply i).comp measurable_fst)).add
    (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))

private lemma split_bridge [IsProbabilityMeasure P] (D : p.Driver P) (hh : 0 < h) :
    P.map (fun ω => (fun i => bridge h (D.paths ω i), fun i => D.paths ω i h)) =
      (P.map (fun ω i => bridge h (D.paths ω i))).prod (p.gaussianVec h) := by
  have hp : MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => fun t => w t) inferInstance =
      (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ≥0, ℝ)) := by
    rw [MeasurableSpace.comap_process_pi (fun t (w : C(ℝ≥0, ℝ)) => w t),
      ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  have hi (i : Fin p.n) : IndepFun (fun ω => bridge h (D.paths ω i))
      (fun ω => D.paths ω i h) P := by
    rw [IndepFun_iff_Indep, ← hp, MeasurableSpace.comap_comp]
    exact (IndepFun_iff_Indep _ _ _).mp (bridge_indep (D.brownian i) hh)
  rw [D.split_law (bridge_meas h) (ContinuousMap.measurable_eval h) hi,
    D.map_coords (ContinuousMap.measurable_eval h)]
  congr 1
  unfold gaussianVec
  congr 1
  exact funext fun i => ((D.brownian i).hasLaw_eval h).map_eq

private lemma gaussian_lower (p : FoodChainParams) (hh : 0 < h) (hm : 0 < M) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ S : Set (State p), MeasurableSet S → S ⊆ closedBall 0 M →
      c * volume S ≤ p.gaussianVec h S := by
  let f (x : State p) := ∏ i, gaussianPDFReal 0 h (x i)
  have hcont : Continuous f := by
    simp only [f, gaussianPDFReal_def]
    fun_prop (disch := positivity)
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall 0 M).exists_isMinOn
    (nonempty_closedBall.mpr hm.le) hcont.continuousOn
  have hpos : 0 < f x := Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ hh.ne'
  refine ⟨ENNReal.ofReal (f x), ENNReal.ofReal_pos.mpr hpos, fun S hS hsub => ?_⟩
  have hs : SigmaFinite (volume.withDensity (gaussianPDF 0 h)) := by
    rw [← gaussianReal_of_var_ne_zero 0 hh.ne']
    infer_instance
  have hd : p.gaussianVec h = (volume : Measure (State p)).withDensity
      (fun y => ENNReal.ofReal (f y)) := by
    simp only [gaussianVec, gaussianReal_of_var_ne_zero 0 hh.ne', volume_pi]
    rw [Measure.pi_withDensity (f := fun _ : Fin p.n => gaussianPDF 0 h)
      (fun _ => measurable_gaussianPDF 0 h)]
    congr 1
    funext y
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg 0 h (y i))).symm
  rw [hd, withDensity_apply _ hS, ← setLIntegral_const]
  exact setLIntegral_mono' hS fun y hy => ENNReal.ofReal_le_ofReal (hx (hsub hy))

private lemma image_lower (p : FoodChainParams) (hh : 0 < h) (hm : 0 < M) (K : ℝ≥0) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ F : State p → State p, Measurable F →
      LipschitzOnWith K F (closedBall 0 M) → closedBall 0 1 ⊆ F '' closedBall 0 M →
      ∀ S, MeasurableSet S → c * volume (S ∩ closedBall 0 1) ≤ p.gaussianVec h (F ⁻¹' S) := by
  obtain ⟨c, hc, hlow⟩ := gaussian_lower p hh hm
  let d := (K : ℝ≥0∞) ^ Fintype.card (Fin p.n) + 1
  have hd : d ≠ 0 := by unfold d; positivity
  have hd' : d ≠ ∞ := by unfold d; finiteness
  refine ⟨c * d⁻¹, ENNReal.mul_pos hc.ne' (ENNReal.inv_ne_zero.mpr hd'), ?_⟩
  intro F hf hl hcover S hS
  let E := (F ⁻¹' S) ∩ closedBall 0 M
  have hsub : S ∩ closedBall 0 1 ⊆ F '' E := by
    rintro y ⟨hy, hy'⟩
    obtain ⟨e, he, rfl⟩ := hcover hy'
    exact ⟨e, ⟨hy, he⟩, rfl⟩
  have hv := (hl.mono (show E ⊆ _ from inter_subset_right)).hausdorffMeasure_image_le
    (d := (Fintype.card (Fin p.n) : ℝ)) (by positivity)
  rw [hausdorffMeasure_pi_real, ENNReal.rpow_natCast] at hv
  have hvol : volume (S ∩ closedBall 0 1) ≤ d * volume E := by
    exact (measure_mono hsub).trans (hv.trans
      (mul_le_mul_of_nonneg_right le_self_add bot_le))
  apply (mul_le_mul_of_nonneg_left hvol bot_le).trans
  rw [← mul_assoc, mul_assoc c, ENNReal.inv_mul_cancel hd hd', mul_one]
  exact (hlow E ((hf hS).inter measurableSet_closedBall) inter_subset_right).trans
    (measure_mono inter_subset_left)

private def G (p : FoodChainParams) := p.Gamma.transpose.mulVecLin.toContinuousLinearMap

private def J (p : FoodChainParams) := p.Gamma.transpose⁻¹.mulVecLin.toContinuousLinearMap

private lemma right_inv (hp : p.cov.PosDef) (x : State p) : G p (J p x) = x := by
  have hdet := hp.det_pos.ne'
  rw [cov, Matrix.det_mul] at hdet
  change p.Gamma.transpose.mulVec (p.Gamma.transpose⁻¹.mulVec x) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdet)), Matrix.one_mulVec]

private lemma hit_ball (hp : p.cov.PosDef) (hz : 0 ≤ Z) {z : State p} (hz' : ‖z‖ ≤ Z)
    {g : State p → State p} (hm : M = 1 + ‖J p‖ * (2 + Z))
    (hb : ∀ e, ‖e‖ ≤ M → ‖g e‖ ≤ 1)
    (hl : ∀ e, ‖e‖ ≤ M → ∀ f, ‖f‖ ≤ M →
      ‖g e - g f‖ ≤ (1 / (2 * (1 + ‖J p‖))) * ‖e - f‖) :
    closedBall 0 1 ⊆ (fun e => z + G p e + g e) '' closedBall 0 M := by
  intro y hy
  have hy' := mem_closedBall_zero_iff.mp hy
  let f (e : State p) := J p (y - z - g e)
  have hm' : 0 < M := by rw [hm]; positivity
  have hf : MapsTo f (closedBall 0 M) (closedBall 0 M) := by
    intro e he
    apply mem_closedBall_zero_iff.mpr
    apply ((J p).le_opNorm _).trans
    rw [hm]
    apply le_add_of_nonneg_of_le zero_le_one
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    linarith [norm_sub_le y z, norm_sub_le (y - z) (g e), hb e (mem_closedBall_zero_iff.mp he)]
  have hcon : ContractingWith (1 / 2 : ℝ≥0) (hf.restrict f _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro e v
    change dist (f e) (f v) ≤ _ * dist (e.val) (v.val)
    rw [dist_eq_norm, dist_eq_norm]
    unfold f
    rw [← map_sub, sub_sub_sub_cancel_left]
    apply ((J p).le_opNorm _).trans
    rw [norm_sub_rev (g v) (g e)]
    apply (mul_le_mul_of_nonneg_left (hl e (mem_closedBall_zero_iff.mp e.property)
      v (mem_closedBall_zero_iff.mp v.property)) (norm_nonneg _)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    push_cast
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨e, he, heq, _⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hf hcon (mem_closedBall_self hm'.le) (edist_ne_top _ _)
  refine ⟨e, he, ?_⟩
  have hh : G p e = y - z - g e := (congrArg (G p) heq.symm).trans (right_inv hp _)
  change z + G p e + g e = _
  rw [hh]
  abel

private lemma pin_input (hh : 0 < h) (w : p.Paths) (z e : State p)
    (h0 : ∀ i, w i 0 = 0) (h1 : ∀ i, w i h = 0) :
    p.input z (pin h w e) h = z + G p e := by
  change z + p.Gamma.transpose.mulVec _ = z + p.Gamma.transpose.mulVec e
  congr 2
  funext i
  simp [pin, h0, h1, show (h : ℝ) ≠ 0 from (show (0 : ℝ) < h from hh).ne']

private lemma pin_bounds (p : FoodChainParams) (hz : 0 ≤ Z) (hr : 0 ≤ R) (hm : 0 ≤ M) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ (h : ℝ≥0), 0 < h → ∀ w : p.Paths, p.excursion h w ≤ R →
      ∀ z, ‖z‖ ≤ Z → ∀ e, ‖e‖ ≤ M → ∀ t ∈ Icc (0 : ℝ) h,
      ‖p.input z (pin h w e) t‖ ≤ U ∧ ∀ f : State p,
        ‖p.input z (pin h w e) t - p.input z (pin h w f) t‖ ≤ ‖G p‖ * ‖e - f‖ := by
  refine ⟨Z + ‖G p‖ * (R + R + M), by positivity, ?_⟩
  intro h hh w hw z hz' e he t ht
  have ht' : t.toNNReal ≤ h := by simpa using Real.toNNReal_le_toNNReal ht.2
  let c := t / h
  have hc : 0 ≤ c := div_nonneg ht.1 h.coe_nonneg
  have hc1 : c ≤ 1 := (div_le_one (show (0 : ℝ) < h from hh)).mpr ht.2
  let a : State p := fun j => w j t.toNNReal
  let b : State p := fun j => w j 0
  have ha : ‖a‖ ≤ R := (p.norm_le_excursion w ht').trans hw
  have hb : ‖b‖ ≤ R := (p.norm_le_excursion w bot_le).trans hw
  have hp (v : State p) : p.input z (pin h w v) t = z + G p (a - b + c • v) := by
    unfold input
    change z + p.Gamma.transpose.mulVec _ = z + p.Gamma.transpose.mulVec _
    congr 2
    funext i
    simp [pin, min_eq_left ht.2, Real.coe_toNNReal _ ht.1, c, a, b]
    ring
  have hm' (v : State p) : ‖c • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_of_le_one_left (norm_nonneg _) hc1
  rw [hp]
  constructor
  · apply (norm_add_le _ _).trans
    apply add_le_add hz'
    apply ((G p).le_opNorm _).trans
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add ha hb)) ((hm' _).trans he))) (norm_nonneg _)
  intro f
  rw [hp, add_sub_add_left_eq_sub, ← map_sub, add_sub_add_left_eq_sub, ← smul_sub]
  exact ((G p).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hm' _) (norm_nonneg _))

private lemma level_bound (p : FoodChainParams) {U : ℝ} (hu : 0 ≤ U) :
    ∃ A : ℝ, ∀ {u q h}, p.Segment u q h → h ≤ 1 → (∀ t ∈ Icc 0 h, ‖u t‖ ≤ U) →
      ∀ t ∈ Icc 0 h, ∀ i, p.levels u q t i ≤ A := by
  obtain ⟨C, hc, hC⟩ := p.segment_bound
  refine ⟨U + C * (1 + U), ?_⟩
  intro u q h hs hh hb t ht i
  have hu' (s) (h' : s ∈ Icc 0 t) (j) : u s j ≤ U :=
    (le_abs_self _).trans ((norm_le_pi_norm (u s) j).trans (hb s ⟨h'.1, h'.2.trans ht.2⟩))
  have hi := hC (hs.restrict ht.2) ht.1 hu hu'
  have hl : p.logStep t (q t) i ≤ ‖p.logStep t (q t)‖ :=
    (le_abs_self _).trans (norm_le_pi_norm (p.logStep t (q t)) i)
  change u t i + p.logStep t (q t) i ≤ _
  linarith [hu' t ⟨ht.1, le_rfl⟩ i, norm_nonneg (q t), mul_le_mul_of_nonneg_left
    (ht.2.trans hh) hc.le]

private lemma endpoint_bounds (p : FoodChainParams) (hz : 0 ≤ Z) (hr : 0 ≤ R) (hm : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (h : ℝ≥0), 0 < h → (h : ℝ) ≤ 1 →
      ∀ w : p.Paths, p.excursion h w ≤ R → ∀ z, ‖z‖ ≤ Z →
      let g := fun e => p.logStep h (p.cumulative h z (pin h w e) h)
      ∀ e, ‖e‖ ≤ M → ‖g e‖ ≤ K * h ∧
        ∀ f, ‖f‖ ≤ M → ‖g e - g f‖ ≤ K * h * ‖e - f‖ := by
  obtain ⟨U, hu, hU⟩ := pin_bounds p hz hr hm
  obtain ⟨A, hA⟩ := level_bound p hu
  obtain ⟨C, hc, hC⟩ := p.segment_stability A 1
  let B := (p.chainMatrix p.n).mulVecLin.toContinuousLinearMap
  let b := p.chainRHS p.n le_rfl
  let K := 1 + ‖B‖ * exp A + ‖b‖ + ‖B‖ * C * ‖G p‖
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro h hh hh' w hw z hz'
  let u := fun e => p.input z (pin h w e)
  let q := fun e => p.cumulative h z (pin h w e)
  have hs (e) : p.Segment (u e) (q e) h := p.cumulative_segment h z _
  have hb (e) (he : ‖e‖ ≤ M) := hA (hs e) hh' fun t ht => (hU h hh w hw z hz' e he t ht).1
  have heq (e) : p.logStep h (q e h) = B (q e h) - (h : ℝ) • b := by
    funext i
    change _ - _ * (h : ℝ) = _ - (h : ℝ) * _
    rw [mul_comm _ (h : ℝ)]
    rfl
  intro g e he
  have hnorm : ‖q e h‖ ≤ exp A * h := by
    have hd (t) (ht : t ∈ Icc (0 : ℝ) h) : HasDerivWithinAt (q e)
        (fun i => exp (p.levels (u e) (q e) t i)) (Icc (0 : ℝ) h) t :=
      (hasDerivAt_pi.mpr ((hs e).deriv t ht)).hasDerivWithinAt
    have hu' (t) (ht : t ∈ Icc (0 : ℝ) h) :
        ‖fun i => exp (p.levels (u e) (q e) t i)‖ ≤ exp A := by
      apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
      intro i
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (hb e he t ht i)
    simpa [(hs e).start, abs_of_nonneg h.coe_nonneg] using
      (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hu'
        (left_mem_Icc.mpr h.coe_nonneg) (right_mem_Icc.mpr h.coe_nonneg)
  have hge (x) : g x = B (q x h) - (h : ℝ) • b := heq x
  constructor
  · rw [hge]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.coe_nonneg]
    have hk : ‖B‖ * exp A + ‖b‖ ≤ K := by
      unfold K
      linarith [show 0 ≤ ‖B‖ * C * ‖G p‖ by positivity]
    linarith [B.le_opNorm (q e h), mul_le_mul_of_nonneg_left hnorm (norm_nonneg B),
      mul_le_mul_of_nonneg_right hk h.coe_nonneg]
  intro f hf
  have hdiff := hC (hs e) (hs f) h.coe_nonneg hh' (show 0 ≤ ‖G p‖ * ‖e - f‖ by positivity)
    (fun t ht => (hU h hh w hw z hz' e he t ht).2 f) (hb e he) (hb f hf)
  rw [hge, hge, sub_sub_sub_cancel_right, ← map_sub]
  apply (B.le_opNorm _).trans
  apply (mul_le_mul_of_nonneg_left hdiff (norm_nonneg B)).trans
  have hk : ‖B‖ * C * ‖G p‖ ≤ K := le_add_of_nonneg_left (by positivity)
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk h.coe_nonneg)
    (norm_nonneg (e - f))]

private lemma common_short (hp : p.cov.PosDef) (hz : 0 ≤ Z) (hr : 0 ≤ R) (hL : 0 < L) :
    ∃ h : ℝ≥0, 0 < h ∧ h ≤ L ∧ ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ w : p.Paths, p.excursion h w ≤ R → (∀ i, w i 0 = 0) → (∀ i, w i h = 0) →
      ∀ z, ‖z‖ ≤ Z → ∀ S, MeasurableSet S → c * volume (S ∩ closedBall 0 1) ≤
        p.gaussianVec h ((fun e => p.drive h z (pin h w e)) ⁻¹' S) := by
  let M := 1 + ‖J p‖ * (2 + Z)
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨K, hk, hK⟩ := endpoint_bounds p hz hr hm.le
  let a := 1 / (2 * (1 + ‖J p‖))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    linarith [norm_nonneg (J p)]
  let h : ℝ≥0 := ⟨min (L : ℝ) (min 1 (a / K)), by positivity⟩
  have hh : 0 < h := show (0 : ℝ) < min (L : ℝ) (min 1 (a / K)) from
    lt_min (show (0 : ℝ) < L from hL) (lt_min zero_lt_one (div_pos ha hk))
  have hle : h ≤ L := min_le_left _ _
  have hh1 : (h : ℝ) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hkh : K * (h : ℝ) ≤ a := by
    rw [mul_comm, ← le_div_iff₀ hk]
    exact (min_le_right _ _).trans (min_le_right _ _)
  let k : ℝ≥0 := ⟨‖G p‖ + 1, by positivity⟩
  obtain ⟨c, hc, hl⟩ := image_lower p hh hm k
  refine ⟨h, hh, hle, c, hc, ?_⟩
  intro w hw hw0 hw1 z hz'
  let g (e : State p) := p.logStep h (p.cumulative h z (pin h w e) h)
  have heq : (fun e => p.drive h z (pin h w e)) = (fun e => z + G p e + g e) := by
    funext e
    exact congrArg (· + g e) (pin_input hh w z e hw0 hw1)
  have hg := hK h hh hh1 w hw z hz'
  have hgb (e) (he : ‖e‖ ≤ M) : ‖g e‖ ≤ 1 := (hg e he).1.trans (hkh.trans ha')
  have hgl (e) (he : ‖e‖ ≤ M) (f) (hf : ‖f‖ ≤ M) : ‖g e - g f‖ ≤ a * ‖e - f‖ :=
    ((hg e he).2 f hf).trans (mul_le_mul_of_nonneg_right hkh (norm_nonneg _))
  apply hl
  · exact (p.drive_continuous h).measurable.comp
      (measurable_const.prodMk ((pin_meas p h).comp measurable_prodMk_left))
  · rw [heq]
    apply LipschitzOnWith.of_dist_le_mul
    intro e he f hf
    have hdiff := hgl e (mem_closedBall_zero_iff.mp he) f (mem_closedBall_zero_iff.mp hf)
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_comm, add_sub_add_left_eq_sub, ← map_sub]
    apply (norm_add_le _ _).trans
    change _ ≤ (‖G p‖ + 1) * ‖e - f‖
    linarith [(G p).le_opNorm (e - f), mul_le_of_le_one_left (norm_nonneg (e - f)) ha']
  rw [heq]
  exact hit_ball hp hz hz' rfl hgb hgl

namespace Driver

variable [IsProbabilityMeasure P] (D : p.Driver P)

private lemma bounded_noise (L : ℝ≥0) :
    ∃ R : ℝ, 0 ≤ R ∧ 0 < P {ω | p.excursion L (D.paths ω) ≤ R} := by
  by_contra! h
  have he : P (⋃ n : ℕ, {ω | p.excursion L (D.paths ω) ≤ n}) = 0 := by
    apply measure_iUnion_null
    intro n
    exact le_bot_iff.mp (h n (Nat.cast_nonneg _))
  have huniv : (⋃ n : ℕ, {ω | p.excursion L (D.paths ω) ≤ n}) = univ := by
    exact eq_univ_of_forall fun ω => mem_iUnion.mpr (exists_nat_ge (p.excursion L (D.paths ω)))
  rw [huniv, measure_univ] at he
  exact one_ne_zero he

private lemma small_step (hp : p.cov.PosDef) (hz : 0 ≤ Z) (hL : 0 < L) :
    ∃ h : ℝ≥0, 0 < h ∧ h ≤ L ∧ ∃ c : ℝ≥0∞, 0 < c ∧ ∀ z, ‖z‖ ≤ Z →
      ∀ S, MeasurableSet S → c * volume (S ∩ closedBall 0 1) ≤ D.law h z S := by
  obtain ⟨R, hr, hR⟩ := D.bounded_noise L
  obtain ⟨h, hh, hle, c, hc, hl⟩ := common_short hp hz (add_nonneg hr hr) hL
  let E := {ω | p.excursion L (D.paths ω) ≤ R}
  have hm : MeasurableSet E := measurableSet_le
    ((p.excursion_continuous L).measurable.comp D.measurable) measurable_const
  let W (ω : Ω) : p.Paths := fun i => bridge h (D.paths ω i)
  let X (ω : Ω) : State p := fun i => D.paths ω i h
  have mw : Measurable W := Measurable.of_eval fun i =>
    (bridge_meas h).comp ((measurable_pi_apply i).comp D.measurable)
  have mx : Measurable X := Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval h).comp ((measurable_pi_apply i).comp D.measurable)
  have he (ω) : pin h (W ω) (X ω) = D.paths ω := by
    funext i
    ext s
    simp [W, X, bridge, pin]
  have hw (ω) (hω : ω ∈ E) : p.excursion h (W ω) ≤ R + R := by
    unfold excursion
    apply (ContinuousMap.norm_le _ (add_nonneg hr hr)).mpr
    intro s
    apply (pi_norm_le_iff_of_nonneg (add_nonneg hr hr)).mpr
    intro i
    have hbound (t : ℝ≥0) (ht : t ≤ L) : ‖D.paths ω i t‖ ≤ R :=
      (norm_le_pi_norm (fun j => D.paths ω j t) i).trans
        ((p.norm_le_excursion (D.paths ω) ht).trans hω)
    have hs := s.property.2
    change ‖D.paths ω i s - ((min s.val h : ℝ≥0) : ℝ) / h * D.paths ω i h‖ ≤ _
    rw [min_eq_left hs]
    apply (norm_sub_le _ _).trans
    apply add_le_add (hbound s (hs.trans hle))
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one
      (show 0 < (h : ℝ) from hh)).mpr hs)).trans (hbound h hle)
  refine ⟨h, hh, hle, P E * c, ENNReal.mul_pos hR.ne' hc.ne', ?_⟩
  intro z hZ S hS
  let f (x : p.Paths × State p) := p.drive h z (pin h x.1 x.2)
  have hf : Measurable f :=
    (p.drive_continuous h).measurable.comp (measurable_const.prodMk (pin_meas p h))
  have hp' : Measurable (fun ω => (W ω, X ω)) := mw.prodMk mx
  have hlaw : D.law h z = ((P.map W).prod (p.gaussianVec h)).map f := by
    rw [show (P.map W).prod (p.gaussianVec h) = P.map (fun ω => (W ω, X ω)) from
      (split_bridge D hh).symm, Measure.map_map hf hp']
    simp only [law, f, Function.comp_def, he]
  rw [hlaw, Measure.map_apply hf hS, Measure.prod_apply (hf hS),
    lintegral_map (measurable_measure_prodMk_left (hf hS)) mw, mul_assoc, mul_comm (P E),
    ← setLIntegral_const]
  refine le_trans ?_ (setLIntegral_le_lintegral E _)
  apply setLIntegral_mono' hm
  intro ω hω
  have h0 (i) : W ω i 0 = 0 := by simp [W, bridge, D.zero]
  have h1 (i) : W ω i h = 0 := by
    simp [W, bridge, show (h : ℝ) ≠ 0 from (show 0 < (h : ℝ) from hh).ne']
  exact hl (W ω) (hw ω hω) h0 h1 z hZ S hS

private lemma bounded_states (L : ℝ≥0) (hz : 0 ≤ Z) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ c : ℝ≥0∞, 0 < c ∧ ∀ s, s ≤ L → ∀ z, ‖z‖ ≤ Z →
      c ≤ D.law s z (closedBall 0 R) := by
  obtain ⟨R, hr, hR⟩ := D.bounded_noise L
  obtain ⟨C, hc, hC⟩ := p.segment_bound
  let U := Z + ‖G p‖ * R
  have hu : 0 ≤ U := by unfold U; positivity
  refine ⟨U + C * (L + U), by positivity, _, hR, ?_⟩
  intro s hs z hZ
  have hm : Measurable (fun ω => p.drive s z (D.paths ω)) :=
    (p.drive_continuous s).measurable.comp (measurable_const.prodMk D.measurable)
  rw [law, Measure.map_apply hm measurableSet_closedBall]
  apply measure_mono
  intro ω hω
  have hinput (t : ℝ) (ht : t ∈ Icc (0 : ℝ) s) : ‖p.input z (D.paths ω) t‖ ≤ U := by
    have he : p.input z (D.paths ω) t = z + G p (fun i => D.paths ω i t.toNNReal) := by
      simp only [input, D.zero, sub_zero]; rfl
    rw [he]
    apply (norm_add_le _ _).trans
    apply add_le_add hZ
    apply ((G p).le_opNorm _).trans
    have hle : t.toNNReal ≤ s := by simpa using Real.toNNReal_le_toNNReal ht.2
    exact mul_le_mul_of_nonneg_left ((p.norm_le_excursion (D.paths ω) (hle.trans hs)).trans hω)
      (norm_nonneg _)
  have hb := hC (p.cumulative_segment s z (D.paths ω)) s.coe_nonneg hu (fun t ht i =>
    (le_abs_self _).trans ((norm_le_pi_norm (p.input z (D.paths ω) t) i).trans (hinput t ht)))
  apply mem_closedBall_zero_iff.mpr
  apply (norm_add_le _ _).trans
  apply add_le_add (hinput s (right_mem_Icc.mpr s.coe_nonneg))
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (NNReal.coe_le_coe.mpr hs) _) hc.le))

/-- For a probability driver with positive definite covariance, at every positive time
there is one nonzero measure dominated by the log transition laws from all initial
levels of norm at most `Z`, for every `Z ≥ 0`. -/
theorem common_measure (hp : p.cov.PosDef) (hL : 0 < L) (hz : 0 ≤ Z) :
    ∃ ν : Measure (State p), ν ≠ 0 ∧ ∀ z, ‖z‖ ≤ Z → ν ≤ D.law L z := by
  obtain ⟨R, hr, d, hd, hd'⟩ := D.bounded_states L hz
  obtain ⟨t, ht, htL, c, hc, hc'⟩ := D.small_step hp hr hL
  let s := L - t
  have he : s + t = L := tsub_add_cancel_of_le htL
  refine ⟨(d * c) • (volume.restrict (closedBall (0 : State p) 1)), ?_, ?_⟩
  · intro h
    have hz' := congrArg (fun μ : Measure (State p) => μ univ) h
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, FunLike.coe_zero, Pi.zero_apply] at hz'
    exact mul_ne_zero (mul_ne_zero hd.ne' hc.ne')
      (measure_closedBall_pos volume _ zero_lt_one).ne' hz'
  intro z hZ
  apply Measure.le_iff.mpr
  intro S hS
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hS,
    show D.law L z = (D.law s z).bind (D.law t) by rw [← D.law_add, he],
    Measure.bind_apply hS (D.law_measurable t).aemeasurable]
  have h1 := hd' s tsub_le_self z hZ
  rw [mul_assoc, mul_comm d]
  apply (mul_le_mul_of_nonneg_left h1 bot_le).trans
  rw [← setLIntegral_const]
  refine le_trans ?_ (setLIntegral_le_lintegral (closedBall (0 : State p) R) _)
  apply setLIntegral_mono' measurableSet_closedBall
  intro y hy
  exact hc' y (mem_closedBall_zero_iff.mp hy) S hS

end Driver

end Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams
