/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import MathlibExt.Probability.LogarithmicPotential
import all MathlibExt.Probability.LogarithmicPotential
import MathlibExt.Analysis.Complex.CauchyGreen
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Recovery from the planar logarithmic potential

The singular part of the kernel is integrable on the unit disk, uniformly under
translation; the logarithmic moment controls the positive part. For the distributional
identity, integrate by parts along horizontal and vertical lines. Almost every such line
misses the pole, and the Cauchy–Pompeiu formula evaluates the resulting first-order integral.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology ContDiff

namespace WantedExt.Probability.LogarithmicPotential

private noncomputable def nearLog (z : ℂ) : ℝ := max (-Real.log ‖z‖) 0

private noncomputable def moment (z : ℂ) : ℝ := Real.log (1 + ‖z‖)

private lemma moment_nonneg (z : ℂ) : 0 ≤ moment z :=
  Real.log_nonneg (by linarith [norm_nonneg z])

private lemma nearLog_integrable : Integrable nearLog := by
  have hm : Measurable nearLog := by unfold nearLog; fun_prop
  have hl : LocallyIntegrable nearLog volume := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
      (by norm_num [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex]) _
      hm.aestronglyMeasurable
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z hz
    have hp := norm_pos_iff.mpr hz
    rw [Real.rpow_neg_one, one_mul, nearLog, Real.norm_of_nonneg (le_max_right _ _)]
    apply max_le _ (inv_nonneg.mpr hp.le)
    rw [← Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hp)]
  have hb := hl.integrableOn_isCompact (isCompact_closedBall (0 : ℂ) 1)
  convert hb.integrable_indicator measurableSet_closedBall using 1
  ext z
  by_cases h : z ∈ closedBall (0 : ℂ) 1
  · simp [h]
  · have hn : 1 ≤ ‖z‖ := le_of_lt (lt_of_not_ge (fun hz => h (mem_closedBall_zero_iff.mpr hz)))
    simp [h, nearLog, max_eq_right (neg_nonpos.mpr (Real.log_nonneg hn))]

private lemma nearLog_prod (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Integrable (fun p : ℂ × ℂ => nearLog (p.1 - p.2)) (volume.prod μ) := by
  have hm : Measurable nearLog := by unfold nearLog; fun_prop
  apply (integrable_prod_iff' (hm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).2
  refine ⟨Eventually.of_forall fun w => nearLog_integrable.comp_sub_right w, ?_⟩
  change Integrable (fun w : ℂ => ∫ z : ℂ, ‖nearLog (z - w)‖) μ
  simpa only [integral_sub_right_eq_self (fun z => ‖nearLog z‖)] using
    (integrable_const (μ := μ) (∫ z : ℂ, ‖nearLog z‖))

private lemma log_le_moments (z w : ℂ) : Real.log ‖z - w‖ ≤ moment z + moment w := by
  by_cases h : z = w
  · subst w
    simpa only [sub_self, norm_zero, Real.log_zero] using
      add_nonneg (moment_nonneg z) (moment_nonneg z)
  have hx := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have h₁ : 0 < 1 + ‖z‖ := by positivity
  have h₂ : 0 < 1 + ‖w‖ := by positivity
  rw [moment, moment, ← Real.log_mul h₁.ne' h₂.ne']
  apply Real.log_le_log hx
  nlinarith [norm_sub_le z w, mul_nonneg (norm_nonneg z) (norm_nonneg w)]

private lemma moment_integrable (μ : Measure ℂ)
    (h : (∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂μ) < ⊤) : Integrable moment μ := by
  refine ⟨(by unfold moment; fun_prop : Measurable moment).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hn (w : ℂ) : ‖moment w‖ = moment w := Real.norm_of_nonneg (moment_nonneg w)
  simp only [hn]
  exact h

private lemma kernel_integrable (μ : Measure ℂ) [IsFiniteMeasure μ] (hm : Integrable moment μ)
    (z : ℂ) (hn : Integrable (fun w => nearLog (z - w)) μ) :
    Integrable (fun w => Real.log ‖z - w‖) μ := by
  refine (hn.add ((integrable_const (moment z)).add hm)).mono'
    (Real.measurable_log.comp (measurable_const.sub measurable_id).norm).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_le]
  change -(nearLog (z - w) + (moment z + moment w)) ≤ Real.log ‖z - w‖ ∧
    Real.log ‖z - w‖ ≤ nearLog (z - w) + (moment z + moment w)
  constructor
  · linarith [le_max_left (-Real.log ‖z - w‖) 0, moment_nonneg z, moment_nonneg w,
      show nearLog (z - w) = max (-Real.log ‖z - w‖) 0 from rfl]
  · linarith [log_le_moments z w, show 0 ≤ nearLog (z - w) from le_max_right _ _]

private lemma potential_ae (μ : Measure ℂ) [IsFiniteMeasure μ] (hm : Integrable moment μ) :
    ∀ᵐ z : ℂ, logarithmicPotential μ z = ((-(∫ w, Real.log ‖z - w‖ ∂μ) : ℝ) : EReal) := by
  have hdiag : ∀ᵐ z : ℂ, ∀ᵐ w ∂μ, z ≠ w := by
    have hr : ∀ᵐ w ∂μ, ∀ᵐ z : ℂ, z ≠ w := Eventually.of_forall fun w => Measure.ae_ne volume w
    have hmeas : MeasurableSet {p : ℂ × ℂ | p.1 ≠ p.2} :=
      (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet
    exact (Measure.ae_ae_comm (p := fun z w : ℂ => z ≠ w) hmeas).2 hr
  filter_upwards [hdiag, (nearLog_prod μ).prod_right_ae] with z hne hn
  let f (w : ℂ) := Real.log ‖z - w‖
  have hi : Integrable f μ := kernel_integrable μ hm z hn
  have hp := hi.lintegral_lt_top
  have hneg := hi.neg.lintegral_lt_top
  let lp := ∫⁻ w, ENNReal.ofReal (f w) ∂μ
  let ln := ∫⁻ w, ENNReal.ofReal (-f w) ∂μ
  have heq : logarithmicPotential μ z = (ln : EReal) - (lp : EReal) := by
    let L (w : ℂ) := ENNReal.log (ENNReal.ofReal ‖z - w‖)
    have hl : ∀ᵐ w ∂μ, L w = (f w : EReal) := hne.mono fun w hw =>
      ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw))
    have hn' : (∫⁻ w, (-(L w)).toENNReal ∂μ) = ln := lintegral_congr_ae (hl.mono fun w hw => by
      change (-L w).toENNReal = ENNReal.ofReal (-f w)
      rw [hw, ← EReal.coe_neg, EReal.real_coe_toENNReal])
    have hp' : (∫⁻ w, (L w).toENNReal ∂μ) = lp := lintegral_congr_ae (hl.mono fun w hw => by
      change (L w).toENNReal = ENNReal.ofReal (f w)
      rw [hw, EReal.real_coe_toENNReal])
    change ((∫⁻ w, (-(L w)).toENNReal ∂μ) : EReal) - ((∫⁻ w, (L w).toENNReal ∂μ) : EReal) = _
    rw [hn', hp']
  rw [heq, ← EReal.coe_ennreal_toReal (x := ln) hneg.ne,
    ← EReal.coe_ennreal_toReal (x := lp) hp.ne, ← EReal.coe_sub]
  congr 1
  change ln.toReal - lp.toReal = -(∫ w, f w ∂μ)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, neg_sub]

private lemma moment_continuous : Continuous moment := by
  unfold moment
  exact (continuous_const.add continuous_norm).log fun z => (show 0 < 1 + ‖z‖ by positivity).ne'

private lemma kernel_compact (μ : Measure ℂ) [IsFiniteMeasure μ] (hm : Integrable moment μ)
    {K : Set ℂ} (hK : IsCompact K) :
    Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) ((volume.restrict K).prod μ) := by
  let ρ : Measure ℂ := volume.restrict K
  let : IsFiniteMeasure ρ := ⟨by simpa [ρ] using hK.measure_lt_top (μ := volume)⟩
  have h₁ : Integrable (fun p : ℂ × ℂ => nearLog (p.1 - p.2)) (ρ.prod μ) :=
    (nearLog_prod μ).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have h₂ : Integrable moment ρ := moment_continuous.continuousOn.integrableOn_compact hK
  have h₃ := h₂.mul_prod (integrable_const (μ := μ) (1 : ℝ))
  have h₄ := (integrable_const (μ := ρ) (1 : ℝ)).mul_prod hm
  apply (h₁.add (h₃.add h₄)).mono'
    (Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).aestronglyMeasurable
  filter_upwards with p
  change ‖Real.log ‖p.1 - p.2‖‖ ≤ nearLog (p.1 - p.2) + (moment p.1 * 1 + 1 * moment p.2)
  simp only [one_mul, mul_one, Real.norm_eq_abs, abs_le]
  constructor
  · linarith [show -Real.log ‖p.1 - p.2‖ ≤ nearLog (p.1 - p.2) from le_max_left _ _,
      moment_nonneg p.1, moment_nonneg p.2]
  · linarith [log_le_moments p.1 p.2, show 0 ≤ nearLog (p.1 - p.2) from le_max_right _ _]

private lemma potential_locallyIntegrable (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hm : Integrable moment μ) : LocallyIntegrable (fun z => (logarithmicPotential μ z).toReal)
      (volume : Measure ℂ) := by
  refine locallyIntegrable_iff.mpr fun K hK =>
    (kernel_compact μ hm hK).integral_prod_left.neg.congr ?_
  filter_upwards [ae_restrict_of_ae (μ := volume) (s := K) (potential_ae μ hm)] with z hz
  simp [hz]

private lemma shift_local {f : ℂ → ℝ} (hf : LocallyIntegrable f volume) (w : ℂ) :
    LocallyIntegrable (fun z => f (z - w)) volume := by
  classical
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  let S := (fun z : ℂ => z - w) '' K
  have hc : IsCompact S := hK.image (continuous_id.sub continuous_const)
  have hi := ((hf.integrableOn_isCompact hc).integrable_indicator hc.measurableSet).comp_sub_right w
  apply hi.integrableOn.congr_fun _ hK.measurableSet
  intro z hz
  exact indicator_of_mem (mem_image_of_mem _ hz) _

private lemma inv_local (w : ℂ) : LocallyIntegrable (fun z : ℂ => ‖z - w‖⁻¹) volume := by
  apply shift_local (f := fun z : ℂ => ‖z‖⁻¹) _ w
  apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by norm_num [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex]) _
    (by fun_prop)
  filter_upwards with z
  simp [Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]

private lemma log_local (w : ℂ) : LocallyIntegrable (fun z : ℂ => Real.log ‖z - w‖) volume := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  have hm : IntegrableOn (fun z => moment z + moment w) K volume :=
    (moment_continuous.add continuous_const).continuousOn.integrableOn_compact hK
  apply ((nearLog_integrable.comp_sub_right w).integrableOn.add hm).mono'
    (Real.measurable_log.comp (measurable_id.sub measurable_const).norm).aestronglyMeasurable
  filter_upwards with z
  change ‖Real.log ‖z - w‖‖ ≤ nearLog (z - w) + (moment z + moment w)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [show -Real.log ‖z - w‖ ≤ nearLog (z - w) from le_max_left _ _,
      moment_nonneg z, moment_nonneg w]
  · linarith [log_le_moments z w, show 0 ≤ nearLog (z - w) from le_max_right _ _]

-- Apply the one-dimensional fundamental theorem on every nonsingular slice.
private lemma integral_of_slices {F D : ℂ → ℝ} (hF : Integrable F) (hD : Integrable D)
    (e : ℝ × ℝ ≃ᵐ ℂ) (he : MeasurePreserving e volume volume)
    (h : ∀ᵐ y : ℝ, ∀ x, HasDerivAt (fun t => F (e (y, t))) (D (e (y, x))) x) :
    ∫ z, D z = 0 := by
  have hi := (he.integrable_comp_emb e.measurableEmbedding).mpr hD
  have hj := (he.integrable_comp_emb e.measurableEmbedding).mpr hF
  rw [Measure.volume_eq_prod] at hi hj
  rw [← he.integral_comp e.measurableEmbedding D, Measure.volume_eq_prod]
  change (∫ p, (D ∘ e) p ∂(volume.prod volume)) = 0
  rw [integral_prod _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [h, hi.prod_right_ae, hj.prod_right_ae] with y hy hdy hfy
  exact integral_eq_zero_of_hasDerivAt_of_integrable hy hdy hfy

private lemma deriv_log_coord {p : ℝ → ℂ} {x : ℝ} {v w : ℂ}
    (hd : HasDerivAt p v x) (hne : p x ≠ w) :
    HasDerivAt (fun t => Real.log ‖p t - w‖) (v / (p x - w)).re x := by
  let q := fun t => p t - w
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd.sub_const w)
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hd.sub_const w)
  change HasDerivAt (fun t => (q t).re) v.re x at hr
  change HasDerivAt (fun t => (q t).im) v.im x at hi
  have hsq (t) : (q t).re ^ 2 + (q t).im ^ 2 = ‖p t - w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sq, q]
  have hp : (q x).re ^ 2 + (q x).im ^ 2 ≠ 0 := by
    rw [hsq]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have he (t) : Real.log ‖p t - w‖ = Real.log ((q t).re ^ 2 + (q t).im ^ 2) / 2 := by
    rw [hsq, Real.log_pow]; push_cast; ring
  simp_rw [he]
  apply ((((hr.pow 2).add (hi.pow 2)).log hp).div_const 2).congr_deriv
  rw [Complex.div_re]
  dsimp only [Pi.add_apply, Pi.pow_apply]
  norm_num [Complex.normSq_apply, q, sq, div_eq_mul_inv]
  ring

private noncomputable def dir (f : ℂ → ℝ) (v : ℂ) (z : ℂ) := fderiv ℝ f z v

private lemma dir_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℂ) : ContDiff ℝ ∞ (dir f v) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma dir_compact {f : ℂ → ℝ} (hf : HasCompactSupport f) (v : ℂ) :
    HasCompactSupport (dir f v) :=
  hf.fderiv_apply ℝ v

private lemma trace_dir {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    Laplacian.laplacian f z = dir (dir f 1) 1 z + dir (dir f Complex.I) Complex.I z := by
  have he (v : ℂ) : dir (dir f v) v z = fderiv ℝ (fderiv ℝ f) z v v := by
    have hd := ((hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z).hasFDerivAt
    rw [dir, show dir f v = (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f from rfl,
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hd).fderiv]
    rfl
  rw [he, he, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo]

private lemma weighted_inv {g : ℂ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (w v : ℂ) : Integrable (fun z => (v / (z - w)).re * g z) := by
  have h := (inv_local w).integrable_smul_right_of_hasCompactSupport hg.norm hc.norm
  apply (h.const_mul ‖v‖).mono'
    (((Complex.continuous_re.measurable.comp (measurable_const.div
      (measurable_id.sub measurable_const))).mul hg.measurable).aestronglyMeasurable)
  filter_upwards with z
  change ‖(v / (z - w)).re * g z‖ ≤ ‖v‖ * (‖z - w‖⁻¹ * ‖g z‖)
  rw [norm_mul]
  calc ‖(v / (z - w)).re‖ * ‖g z‖ ≤ ‖v / (z - w)‖ * ‖g z‖ :=
        mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)
    _ = _ := by simp [div_eq_mul_inv, mul_assoc]

private lemma log_parts {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (w v : ℂ) (e : ℝ × ℝ ≃ᵐ ℂ) (he : MeasurePreserving e volume volume)
    (hv : ∀ y x : ℝ, HasDerivAt (fun t => e (y, t)) v x)
    (hfree : ∀ᵐ y : ℝ, ∀ t, e (y, t) ≠ w) :
    (∫ z, Real.log ‖z - w‖ * dir g v z) = -(∫ z, (v / (z - w)).re * g z) := by
  have hlog (f : ℂ → ℝ) (h : Continuous f) (c : HasCompactSupport f) :
      Integrable (fun z => Real.log ‖z - w‖ * f z) := by
    simpa only [smul_eq_mul] using (log_local w).integrable_smul_right_of_hasCompactSupport h c
  have hinv := weighted_inv hg.continuous hc w v
  have hj := hlog _ (dir_smooth hg v).continuous (dir_compact hc v)
  have hzero := integral_of_slices (hlog _ hg.continuous hc) (hinv.add hj) e he (by
    filter_upwards [hfree] with y hy x
    exact (deriv_log_coord (hv y x) (hy x)).mul
      (((hg.differentiable (by simp) (e (y, x))).hasFDerivAt).comp_hasDerivAt x (hv y x)))
  simp only [Pi.add_apply] at hzero
  rw [integral_add hinv hj] at hzero
  linarith

-- The real part of Cauchy–Pompeiu supplies the sum of the two first derivatives.
private lemma fundamental (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (w : ℂ) :
    (∫ z, Real.log ‖z - w‖ * Laplacian.laplacian f z) = 2 * Real.pi * f w := by
  let e := Complex.measurableEquivRealProd.symm
  have he := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  let e' : ℝ × ℝ ≃ᵐ ℂ := MeasurableEquiv.prodComm.trans e
  have he' : MeasurePreserving e' volume volume :=
    he.comp (Measure.measurePreserving_swap (μ := volume) (ν := volume))
  have h1 := log_parts (dir_smooth hf 1) (dir_compact hc 1) w 1 e' he' (by
    intro y x
    have heq : (fun t : ℝ => e' (y, t)) = fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I := by
      funext t
      change (⟨t, y⟩ : ℂ) = _
      apply Complex.ext <;> simp
    rw [heq]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const (y * Complex.I))) (by
    filter_upwards [Measure.ae_ne volume w.im] with y hy x h
    exact hy (congrArg Complex.im h))
  have hI := log_parts (dir_smooth hf Complex.I) (dir_compact hc Complex.I) w Complex.I e he (by
    intro y x
    have heq : (fun t : ℝ => e (y, t)) = fun t : ℝ => (y : ℂ) + (t : ℂ) * Complex.I := by
      funext t
      change (⟨y, t⟩ : ℂ) = _
      apply Complex.ext <;> simp
    rw [heq]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).const_add (y : ℂ)) (by
    filter_upwards [Measure.ae_ne volume w.re] with y hy x h
    exact hy (congrArg Complex.re h))
  let F := fun z => (f z : ℂ)
  have hF : ContDiff ℝ 1 F := Complex.ofRealCLM.contDiff.comp (hf.of_le (by simp))
  have hFc : HasCompactSupport F := hc.comp_left Complex.ofReal_zero
  let b := MathlibExt.Analysis.Complex.HartogsWanted.barDeriv F
  have hb (z : ℂ) : b z = (2 : ℂ)⁻¹ * ((dir f 1 z : ℂ) + Complex.I * (dir f Complex.I z : ℂ)) := by
    have hd := Complex.ofRealCLM.hasFDerivAt.comp z ((hf.differentiable (by simp) z).hasFDerivAt)
    change (2 : ℂ)⁻¹ * (fderiv ℝ F z 1 + Complex.I * fderiv ℝ F z Complex.I) = _
    rw [show fderiv ℝ F z = Complex.ofRealCLM.comp (fderiv ℝ f z) from hd.fderiv]
    rfl
  have hbc : Continuous b := by
    rw [funext hb]
    exact continuous_const.mul ((Complex.continuous_ofReal.comp (dir_smooth hf 1).continuous).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (dir_smooth hf Complex.I).continuous)))
  have hbs : HasCompactSupport b := by
    apply HasCompactSupport.intro hc.isCompact
    intro z hz
    simp [hb, dir, fderiv_of_notMem_tsupport ℝ hz]
  have hbi : Integrable (fun z => b z / (w - z)) := by
    apply ((inv_local w).integrable_smul_right_of_hasCompactSupport hbc.norm hbs.norm).mono'
      (hbc.measurable.div (measurable_const.sub measurable_id)).aestronglyMeasurable
    filter_upwards with z
    simp [norm_sub_rev w z, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hp := congrFun (Complex.cauchyGreenTransform_barDeriv hFc hF) w
  rw [Complex.cauchyGreenTransform_apply'] at hp
  change (Real.pi : ℂ)⁻¹ * (∫ z, b z / (w - z)) = (f w : ℂ) at hp
  have hp' : (∫ z, b z / (w - z)) = (Real.pi : ℂ) * (f w : ℂ) := by
    calc _ = (Real.pi : ℂ) * ((Real.pi : ℂ)⁻¹ * (∫ z, b z / (w - z))) := by
               rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Real.pi_ne_zero), one_mul]
         _ = _ := by rw [hp]
  have hreal := congrArg Complex.re hp'
  have hr : (∫ z, (b z / (w - z)).re) = Real.pi * f w := by
    change (∫ z, Complex.reCLM (b z / (w - z))) = _
    rw [Complex.reCLM.integral_comp_comm hbi]
    simpa using hreal
  have heq (z : ℂ) : (1 / (z - w)).re * dir f 1 z + (Complex.I / (z - w)).re * dir f Complex.I z =
      -(2 * (b z / (w - z)).re) := by
    rw [show w - z = -(z - w) by abel, div_neg, Complex.neg_re, hb]
    simp only [Complex.div_re]
    norm_num [Complex.mul_re, Complex.mul_im]
    ring
  have H (v : ℂ) : Integrable (fun z => Real.log ‖z - w‖ * dir (dir f v) v z) :=
    (log_local w).integrable_smul_right_of_hasCompactSupport
      (dir_smooth (dir_smooth hf v) v).continuous (dir_compact (dir_compact hc v) v)
  simp_rw [trace_dir hf, mul_add]
  rw [integral_add (H 1) (H Complex.I), h1, hI, ← neg_add,
    ← integral_add (weighted_inv (dir_smooth hf 1).continuous (dir_compact hc 1) w 1)
      (weighted_inv (dir_smooth hf Complex.I).continuous (dir_compact hc Complex.I) w Complex.I)]
  simp_rw [heq]
  rw [integral_neg, neg_neg, integral_const_mul, hr, mul_assoc]

private abbrev Tests := TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤

private lemma recovery (μ : Measure ℂ) [IsFiniteMeasure μ] (hm : Integrable moment μ) (φ : Tests) :
    (∫ z, (logarithmicPotential μ z).toReal * Laplacian.laplacian (φ : ℂ → ℝ) z) =
      -(2 * Real.pi) * ∫ w, φ w ∂μ := by
  let F := Laplacian.laplacian (φ : ℂ → ℝ)
  have he : F = fun z => dir (dir φ 1) 1 z + dir (dir φ Complex.I) Complex.I z :=
    funext (trace_dir φ.contDiff)
  have hf : Continuous F := by
    rw [he]
    exact (dir_smooth (dir_smooth φ.contDiff 1) 1).continuous.add
      (dir_smooth (dir_smooth φ.contDiff Complex.I) Complex.I).continuous
  have hc : HasCompactSupport F := by
    rw [he]
    exact (dir_compact (dir_compact φ.hasCompactSupport 1) 1).add
      (dir_compact (dir_compact φ.hasCompactSupport Complex.I) Complex.I)
  let K := tsupport F
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hf
  have hi := (kernel_compact μ hm hc.isCompact).mul_bdd
    (hf.measurable.comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun p : ℂ × ℂ => hB p.1)
  have hK (g : ℂ → ℝ) : (∫ z in K, g z * F z) = ∫ z, g z * F z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport hz]
  change (∫ z, (logarithmicPotential μ z).toReal * F z) = _
  rw [← hK]
  calc _ = -(∫ z in K, ∫ w, Real.log ‖z - w‖ * F z ∂μ) := by
             rw [← integral_neg]
             apply integral_congr_ae
             filter_upwards [ae_restrict_of_ae (μ := volume) (s := K) (potential_ae μ hm)] with z hz
             simp [hz, integral_mul_const]
    _ = -(∫ w, ∫ z in K, Real.log ‖z - w‖ * F z ∂volume ∂μ) := by
             rw [integral_integral_swap (f := fun z w => Real.log ‖z - w‖ * F z) hi]
    _ = _ := by
             simp_rw [hK, show ∀ w, (∫ z, Real.log ‖z - w‖ * F z) = 2 * Real.pi * φ w from
               fundamental φ φ.contDiff φ.hasCompactSupport]
             rw [integral_const_mul, neg_mul]

-- Uniformly approximate a continuous compactly supported test, then cut off the approximant.
private lemma test_ext {μ ν : Measure ℂ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ φ : Tests, (∫ z, φ z ∂μ) = ∫ z, φ z ∂ν) : μ = ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g, hg, he⟩ :=
    (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous).exists_contDiff_dist_le
      (half_pos hε)
  obtain ⟨R, hR, hout⟩ := f.hasCompactSupport.exists_pos_le_norm
  let b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, by linarith⟩
  let φ : Tests := ⟨fun z => b z * g z, b.contDiff.mul hg,
    b.hasCompactSupport.mul_right, subset_univ _⟩
  have hbf (z : ℂ) : b z * f z = f z := by
    by_cases hz : ‖z‖ ≤ R
    · rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz), one_mul]
    · simp [hout z (le_of_not_ge hz)]
  have hd (z : ℂ) : ‖φ z - f z‖ ≤ ε / 2 := by
    change ‖b z * g z - f z‖ ≤ _
    rw [show b z * g z - f z = b z * (g z - f z) by rw [mul_sub, hbf], norm_mul,
      Real.norm_of_nonneg b.nonneg]
    have he' := he z
    rw [dist_eq_norm] at he'
    exact (mul_le_mul_of_nonneg_right (show b z ≤ 1 from b.le_one) (norm_nonneg _)).trans
      (by simpa using he'.le)
  have bound (ρ : Measure ℂ) [IsProbabilityMeasure ρ] : |(∫ z, φ z ∂ρ) - ∫ z, f z ∂ρ| ≤ ε / 2 := by
    have hiφ : Integrable (fun z => φ z) ρ :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have hif : Integrable (fun z => f z) ρ :=
      f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    rw [← integral_sub hiφ hif]
    simpa [Real.norm_eq_abs, measureReal_def] using
      (norm_integral_le_of_norm_le_const (μ := ρ) (Eventually.of_forall hd))
  obtain ⟨hμ, hμ'⟩ := abs_le.mp (bound μ)
  obtain ⟨hν, hν'⟩ := abs_le.mp (bound ν)
  rw [h φ] at hμ hμ'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The logarithmic potential recovers its measure.** For a planar probability measure `μ`
with finite logarithmic moment `∫ log (1 + |w|) dμ(w) < ∞`, its logarithmic potential satisfies
`Δ Uμ = -2π μ`, equivalently `μ = -(1 / (2π)) Δ Uμ`, in the sense of distributions on `ℂ`.
For every smooth compactly supported real test function `φ`, this means
`∫ Uμ(z) Δφ(z) dz = -(2π) ∫ φ(w) dμ(w)`, or equivalently
`∫ φ(w) dμ(w) = -(1 / (2π)) ∫ Uμ(z) Δφ(z) dz`.

The extended-valued potential is finite planar-Lebesgue-almost everywhere, and its real
representative `z ↦ (logarithmicPotential μ z).toReal` is locally integrable. The displayed
integrals use this representative; `EReal.toReal` assigns zero to infinite values, which occur
only on a Lebesgue-null set. Two such probability measures with equal extended-valued
logarithmic potentials planar-Lebesgue-almost everywhere are equal.

Source: C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89,
§4.1, Equation (4.5) and Lemma 4.1, https://doi.org/10.1214/11-PS183. -/
public theorem logarithmicPotential_recovers_measure (μ : Measure ℂ)
    [IsProbabilityMeasure μ]
    (hlog : (∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂μ) < ⊤) :
    (∀ᵐ z ∂(volume : Measure ℂ),
      logarithmicPotential μ z ≠ ⊥ ∧ logarithmicPotential μ z ≠ ⊤) ∧
    LocallyIntegrable (fun z => (logarithmicPotential μ z).toReal) (volume : Measure ℂ) ∧
    (∀ φ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤,
      (∫ z, (logarithmicPotential μ z).toReal *
        Laplacian.laplacian (φ : ℂ → ℝ) z ∂(volume : Measure ℂ)) =
          -(2 * Real.pi) * ∫ w, φ w ∂μ ∧
      (∫ w, φ w ∂μ) = -(1 / (2 * Real.pi)) *
        ∫ z, (logarithmicPotential μ z).toReal *
          Laplacian.laplacian (φ : ℂ → ℝ) z ∂(volume : Measure ℂ)) ∧
    (∀ (ν : Measure ℂ), IsProbabilityMeasure ν →
      (∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂ν) < ⊤ →
      (∀ᵐ z ∂(volume : Measure ℂ), logarithmicPotential μ z = logarithmicPotential ν z) →
      μ = ν) := by
  have hm := moment_integrable μ hlog
  refine ⟨?_, potential_locallyIntegrable μ hm, ?_, ?_⟩
  · filter_upwards [potential_ae μ hm] with z hz
    simp [hz]
  · intro φ
    have h := recovery μ hm φ
    refine ⟨h, ?_⟩
    rw [h]
    field_simp [Real.pi_ne_zero]
  · intro ν hν hlogν he
    apply test_ext
    intro φ
    have he' := integral_congr_ae (he.mono fun z hz => congrArg
      (fun x : EReal => x.toReal * Laplacian.laplacian (φ : ℂ → ℝ) z) hz)
    rw [recovery μ hm φ, recovery ν (moment_integrable ν hlogν) φ] at he'
    exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)) he'

end WantedExt.Probability.LogarithmicPotential
