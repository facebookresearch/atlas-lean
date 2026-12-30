/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannCylinder.LevelSets
import MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnity
import MathlibExt.MeasureTheory.Integral.YoungConvolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spatial estimates for the tissue domain

Use short inward translations to smooth up to the boundary. A finite partition of unity
turns the local approximations into restrictions of smooth functions on the whole space.
-/

open MeasureTheory Set Filter Metric Topology
open scoped Convolution ContDiff ENNReal RealInnerProductSpace
open ContinuousLinearMap (lsmul)
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (partialDeriv)
open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted

namespace MathlibExt.Analysis.PDE.NeumannCylinder
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "SpaceTime" => EuclideanSpace ℝ (Fin 3) × ℝ
noncomputable section

variable {Ω : Set Space} {v : Space → ℝ} {D : Fin 3 → Space → ℝ}

private def Inward (Ω U : Set Space) (a : Space) (r : ℝ) : Prop :=
  ∀ x ∈ Ω ∩ U, ∀ w ∈ ball a r, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ Ω

private theorem inward_at (hΩ : IsSmoothBoundedDomain Ω) {b : Space} (hb : b ∈ closure Ω) :
    ∃ U : TopologicalSpace.Opens Space, b ∈ U ∧ ∃ a : Space, ∃ r > 0, Inward Ω U a r := by
  obtain ⟨ρ, hρ, rfl, hd⟩ := hΩ.exists_definingFunction
  rcases (show ρ b ≤ 0 from closure_minimal
    (show {x | ρ x < 0} ⊆ {x | ρ x ≤ 0} from fun x h => (show ρ x < 0 from h).le)
    (isClosed_le hρ.continuous continuous_const) hb).lt_or_eq with hneg | hzero
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_lt hρ.continuous continuous_const) b hneg
    refine ⟨⟨ball b (r / 2), isOpen_ball⟩, mem_ball_self (by positivity), 0, r / 2,
      by positivity, ?_⟩
    intro x hx w hw t ht
    apply hsub
    apply (dist_triangle (x + t • w) x b).trans_lt
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    have htw := (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt (mem_ball_zero_iff.mp hw)
    linarith [show dist x b < r / 2 from hx.2]
  have hd' : ∃ w, fderiv ℝ ρ b w < 0 := by
    by_contra! hn
    apply hd b hzero
    ext w
    exact le_antisymm (by simpa using hn (-w)) (hn w)
  obtain ⟨w, hw⟩ := hd'
  let F := fun z : Space × Space × ℝ => fderiv ℝ ρ (z.1 + z.2.2 • z.2.1) z.2.1
  have hF : Continuous F := ((hρ.continuous_fderiv (by simp)).comp
    (continuous_fst.add (continuous_snd.snd.smul continuous_snd.fst))).clm_apply continuous_snd.fst
  have hnb : {z | F z < 0} ∈ 𝓝 (b, w, (0 : ℝ)) :=
    (isOpen_lt hF continuous_const).mem_nhds (by simpa [F] using hw)
  obtain ⟨U, hU, V, hV, huv⟩ := mem_nhds_prod_iff.mp hnb
  obtain ⟨W, hW, J, hJ, hwj⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hJ
  obtain ⟨r, hr, hwr⟩ := Metric.mem_nhds_iff.mp
    ((continuous_const_smul (δ⁻¹ : ℝ)).continuousAt.preimage_mem_nhds
      (show W ∈ 𝓝 (δ⁻¹ • δ • w) by simpa [inv_smul_smul₀ hδ.ne'] using hW))
  refine ⟨⟨interior U, isOpen_interior⟩, mem_interior_iff_mem_nhds.mpr hU,
    δ • w, r, hr, ?_⟩
  intro x hx v hv t ht
  let q := δ⁻¹ • v
  let g := fun s : ℝ => ρ (x + s • q)
  have hg (s : ℝ) : HasDerivAt g (fderiv ℝ ρ (x + s • q) q) s := by
    have ha : HasDerivAt (fun s : ℝ => x + s • q) q s := by
      simpa using ((hasDerivAt_id' s).smul_const q).const_add x
    exact (hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s ha
  have hpos := mul_pos ht.1 hδ
  have hdiff : Differentiable ℝ g := fun s => (hg s).differentiableAt
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope g hpos hdiff.continuous.continuousOn
    hdiff.differentiableOn
  have hsJ : s ∈ J := hsub (by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hs.1.le]
    exact hs.2.trans_le (mul_le_of_le_one_left hδ.le ht.2))
  have hder : fderiv ℝ ρ (x + s • q) q < 0 :=
    huv (show (x, q, s) ∈ U ×ˢ V from ⟨interior_subset hx.2, hwj ⟨hwr hv, hsJ⟩⟩)
  rw [← (hg s).deriv, he, sub_zero, div_lt_iff₀ hpos, zero_mul, sub_neg] at hder
  simpa [g, q, mul_smul, smul_inv_smul₀ hδ.ne'] using hder.trans (show g 0 < 0 by
    simpa [g] using hx.1)

private theorem inward_cover (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → TopologicalSpace.Opens Space),
      closure Ω ⊆ ⋃ j, (U j : Set Space) ∧ ∀ j, ∃ a : Space, ∃ r > 0, Inward Ω (U j) a r := by
  classical
  choose U hu hi using fun b : closure Ω => inward_at hΩ b.property
  have hcov : closure Ω ⊆ ⋃ b, (U b : Set Space) :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hu ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hΩ.isBounded.isCompact_closure.elim_finite_subcover
    (fun b => (U b : Set Space)) (fun b => (U b).isOpen) hcov
  refine ⟨↥s, inferInstance, fun i => U i.1, ?_, fun i => hi i.1⟩
  intro x hx
  obtain ⟨b, hb, hx⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iUnion.mpr ⟨⟨b, hb⟩, hx⟩

private def smooth (B : ContDiffBump (0 : Space)) (f : Space → ℝ) : Space → ℝ :=
  f ⋆[lsmul ℝ ℝ] B.normed volume

private theorem smooth_limit {B : ℕ → ContDiffBump (0 : Space)}
    (hr : Tendsto (fun n => (B n).rOut) atTop (𝓝 0)) (hb : ∀ n, (B n).rOut ≤ 2 * (B n).rIn)
    {f : Space → ℝ} (hf : MemLp f 2) :
    Tendsto (fun n => eLpNorm (smooth (B n) f - f) 2 volume) atTop (𝓝 0) := by
  let F n := smooth (B n) f
  have hc (n) : eLpNorm (F n) 2 volume ≤ eLpNorm f 2 volume := by
    have hmass : eLpNorm ((B n).normed volume) 1 volume = 1 := by
      rw [eLpNorm_one_eq_lintegral_eNorm (B n).continuous_normed.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (B n).integrable_normed]
      simp only [Real.norm_of_nonneg ((B n).nonneg_normed _), ContDiffBump.integral_normed,
        ENNReal.ofReal_one]
    have h := YoungConvolution.eLpNorm_convolution_le hf.aestronglyMeasurable
      ((B n).continuous_normed (μ := volume)).aestronglyMeasurable (p := 2) (q := 1) (r := 2)
      (by norm_num) le_rfl (by norm_num) (by norm_num)
    norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat, hmass, mul_one] at h
    exact h
  have hF (n) : MemLp (F n) 2 volume := (hc n).trans_lt hf.eLpNorm_lt_top
  have hpt : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    have ha := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr
      (.of_forall hb) (hf.locallyIntegrable (by norm_num))
    filter_upwards [ha] with x hx
    apply hx.congr'
    filter_upwards with n
    simp only [F, smooth, convolution_lsmul_swap (f := (B n).normed volume),
      convolution_lsmul, smul_eq_mul, mul_comm ((B n).normed volume _)]
  -- Saturation in the triangle inequality and the parallelogram identity give strong convergence.
  have hlim : Tendsto (fun n => eLpNorm (F n + f) 2 volume) atTop
      (𝓝 (eLpNorm (f + f) 2 volume)) := by
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · exact Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => ((hF n).add hf).aestronglyMeasurable)
        _ (hf.add hf).aestronglyMeasurable (hpt.mono fun _ h => h.add tendsto_const_nhds)
    apply limsup_le_of_le (by isBoundedDefault)
    refine .of_forall fun n => (eLpNorm_add_le (by norm_num)).trans ?_
    rw [← two_nsmul, eLpNorm_nsmul]
    simpa [two_mul] using add_le_add_left (hc n) (eLpNorm f 2 volume)
  let u n := (hF n).toLp (F n)
  let v := hf.toLp f
  have hu n : ‖u n‖ ≤ ‖v‖ := by
    simp only [u, v, Lp.norm_toLp]
    exact ENNReal.toReal_mono hf.eLpNorm_ne_top (hc n)
  have hplus : Tendsto (fun n => ‖u n + v‖) atTop (𝓝 (2 * ‖v‖)) := by
    have ht := (ENNReal.tendsto_toReal (hf.add hf).eLpNorm_ne_top).comp hlim
    have he : eLpNorm (f + f) 2 volume = 2 * eLpNorm f 2 volume := by
      rw [← two_nsmul, eLpNorm_nsmul]; norm_num
    simpa only [Function.comp_def, he, ENNReal.toReal_mul, ENNReal.toReal_ofNat, u, v,
      ← MemLp.toLp_add, Lp.norm_toLp] using ht
  have hsub : Tendsto (fun n => ‖u n - v‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (g := fun n => (2 * ‖v‖) ^ 2 - ‖u n + v‖ ^ 2)
      (fun n => ?_) ?_
    · nlinarith [parallelogram_law_with_norm ℝ (u n) v,
        pow_le_pow_left₀ (norm_nonneg _) (hu n) 2]
    · exact (sub_self ((2 * ‖v‖) ^ 2)) ▸
        (tendsto_const_nhds (x := (2 * ‖v‖) ^ 2)).sub (hplus.pow 2)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF f hf).mp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsub

private theorem shift_limit {B : ℕ → ContDiffBump (0 : Space)}
    (hr : Tendsto (fun n => (B n).rOut) atTop (𝓝 0)) (hb : ∀ n, (B n).rOut ≤ 2 * (B n).rIn)
    {a : ℕ → Space} (ha : Tendsto a atTop (𝓝 0)) {f : Space → ℝ} (hf : MemLp f 2) :
    Tendsto (fun n => eLpNorm (fun x => smooth (B n) f (a n + x) - f x) 2 volume) atTop (𝓝 0) := by
  have hn (n) : MemLp (smooth (B n) f) 2 volume := by
    have hm : MemLp ((B n).normed volume) 1 volume := memLp_one_iff_integrable.mpr
      (B n).integrable_normed
    have h := YoungConvolution.eLpNorm_convolution_le hf.aestronglyMeasurable
      hm.aestronglyMeasurable (p := 2) (q := 1) (r := 2)
      (by norm_num) le_rfl (by norm_num) (by norm_num)
    norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at h
    exact h.trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top hm.eLpNorm_lt_top)
  have hs := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hn f hf).mpr (smooth_limit hr hb hf)
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have h := ((DomAddAct.continuous_mk.tendsto _).comp ha).vadd hs
  simp only [Function.comp_def, DomAddAct.mk_zero, zero_vadd, DomAddAct.mk_vadd_toLp] at h
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ f hf).mp h

private theorem smooth_partial (hΩ : IsOpen Ω) (hv : MemLp v 2 (volume.restrict Ω))
    {i : Fin 3} {g : Space → ℝ} (hw : IsWeakPartialDerivOn Ω i v g)
    {x : Space} (B : ContDiffBump (0 : Space)) (hB : closedBall x B.rOut ⊆ Ω) :
    partialDeriv i (smooth B (Ω.indicator v)) x = smooth B (Ω.indicator g) x := by
  let K := B.normed volume
  let ψ := fun y => K (x - y)
  let e : Space := EuclideanSpace.single i 1
  have hK : ContDiff ℝ ∞ K := B.contDiff_normed
  have hc : HasCompactSupport K := B.hasCompactSupport_normed
  have hψ : IsTestFunctionOn Ω ψ := by
    refine ⟨hK.comp (contDiff_const.sub contDiff_id),
      hc.comp_homeomorph (Homeomorph.subLeft x), ?_⟩
    apply (closure_minimal _ (isClosed_closedBall (x := x) (ε := B.rOut))).trans hB
    intro y hy
    have hh : x - y ∈ Function.support (B.normed volume) := hy
    rw [B.support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm, dist_comm] at hh
    exact hh.le
  have hp (y) : partialDeriv i ψ y = -fderiv ℝ K (x - y) e := by
    have hd := (hasFDerivAt_const (𝕜 := ℝ) x y).fun_sub (hasFDerivAt_id y)
    have he := ((hK.differentiable (by simp) _).hasFDerivAt.comp y hd).fderiv
    change fderiv ℝ (K ∘ fun z => x - z) y e = _
    simpa using congrArg (fun T : Space →L[ℝ] ℝ => T e) he
  have hi := ((memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hv
    ).locallyIntegrable (by norm_num)
  rw [partialDeriv, smooth, smooth, (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    hi (hK.of_le (by simp)) x).fderiv, convolution_precompR_apply _ hi (hc.fderiv ℝ)
      (hK.continuous_fderiv (by simp)) x, convolution_lsmul, convolution_lsmul]
  have h := hw ψ hψ
  simp only [hp, mul_neg, integral_neg, neg_inj] at h
  rw [← integral_indicator hΩ.measurableSet, ← integral_indicator hΩ.measurableSet] at h
  simp only [Set.indicator_mul_left] at h
  exact h

private def Approximable (Ω : Set Space) (v : Space → ℝ) (D : Fin 3 → Space → ℝ) : Prop :=
  ∃ u : ℕ → Space → ℝ, (∀ n, IsTestFunctionOn univ (u n)) ∧
    Tendsto (fun n => eLpNorm (u n - v) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun n => eLpNorm (partialDeriv i (u n) - D i) 2 (volume.restrict Ω)) atTop (𝓝 0)

private theorem local_approx (ho : IsOpen Ω) {U : Set Space} {a : Space} {r : ℝ} (hr : 0 < r)
    (hi : Inward Ω U a r) (hv : MemLp v 2 (volume.restrict Ω))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (D i))
    {χ : Space → ℝ} (hχ : IsTestFunctionOn U χ) :
    Approximable Ω (χ * v) (fun i => partialDeriv i χ * v + χ * D i) := by
  let t (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ht (n) : 0 < t n := by unfold t; positivity
  have ht' : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let B (n : ℕ) : ContDiffBump (0 : Space) :=
    ⟨t n * r / 4, t n * r / 2, by have := ht n; positivity, by linarith [mul_pos (ht n) hr]⟩
  let p := fun n => t n • a
  let F (f : Space → ℝ) (n : ℕ) (x : Space) := smooth (B n) (Ω.indicator f) (p n + x)
  have hsm (n) : ContDiff ℝ ∞ (F v n) := by
    have hv' := (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hv
    exact ((B n).hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ)
      (hv'.locallyIntegrable (by norm_num)) (B n).contDiff_normed).comp
        (contDiff_const.add contDiff_id)
  have hclose {f b : Space → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) (hb : MemLp b ∞ volume) :
      Tendsto (fun n => eLpNorm (b * F f n - b * f) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
    have hp : Tendsto p atTop (𝓝 0) := by simpa [p] using ht'.smul_const a
    have hb' : Tendsto (fun n => (B n).rOut) atTop (𝓝 0) := by
      simpa [B] using (ht'.mul_const r).div_const 2
    have hlim := shift_limit hb' (by intro n; dsimp [B]; linarith) hp
      ((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hf)
    have hm : Tendsto (fun n => eLpNorm b ∞ volume *
        eLpNorm (F f n - Ω.indicator f) 2 volume) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul hlim (.inr hb.eLpNorm_ne_top)
      rw [mul_zero] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm (fun _ => bot_le) ?_
    intro n
    dsimp only
    rw [← mul_sub]
    calc
      _ = eLpNorm (b * (F f n - Ω.indicator f)) 2 (volume.restrict Ω) := by
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
        simp [hx]
      _ ≤ _ := (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (f := F f n - Ω.indicator f) 2
          hb.aestronglyMeasurable)
  have hb : MemLp χ ∞ volume := hχ.1.continuous.memLp_of_hasCompactSupport hχ.2.1
  refine ⟨fun n => χ * F v n, fun n => ⟨hχ.1.mul (hsm n), hχ.2.1.mul_right, subset_univ _⟩,
    hclose hv hb, ?_⟩
  intro i
  have hdb : MemLp (partialDeriv i χ) ∞ volume :=
    ((hχ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hχ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ _))
  have hsum := (hclose hv hdb).add (hclose (hD i).1 hb)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) ?_
  intro n
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_add_le (by norm_num))
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  have hder : χ x * partialDeriv i (F v n) x = χ x * F (D i) n x := by
    by_cases hz : χ x = 0
    · simp [hz]
    congr 1
    unfold partialDeriv F
    rw [fderiv_comp_add_left]
    apply smooth_partial ho hv (hD i).2
    intro z hz'
    let q := (t n)⁻¹ • (z - (p n + x))
    have hq : ‖q‖ < r := by
      rw [show q = _ from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht n).le),
        ← div_eq_inv_mul, div_lt_iff₀ (ht n), ← dist_eq_norm]
      have : dist z (p n + x) ≤ t n * r / 2 := hz'
      nlinarith [mul_pos (ht n) hr]
    have hv' := hi x ⟨hx, hχ.2.2 (subset_tsupport _ hz)⟩ (q + a) (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact hq) (t n)
      ⟨ht n, (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr (by simp)⟩
    rw [smul_add, show t n • q = z - (p n + x) from smul_inv_smul₀ (ht n).ne' _,
      show x + (z - (p n + x) + t n • a) = z by unfold p; abel] at hv'
    exact hv'
  have hp : partialDeriv i (χ * F v n) x =
      χ x * partialDeriv i (F v n) x + F v n x * partialDeriv i χ x := by
    simp only [partialDeriv, fderiv_mul (hχ.1.differentiable (by simp) x)
      ((hsm n).differentiable (by simp) x), add_apply, smul_apply, smul_eq_mul]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, hp, hder]
  ring

private theorem sum_approx {ι : Type} [Fintype ι] (ho : IsOpen Ω)
    {χ : ι → Space → ℝ} (hχ : ∀ j, ContDiff ℝ ∞ (χ j)) (h1 : ∀ x ∈ Ω, ∑ j, χ j x = 1)
    (ha : ∀ j, Approximable Ω (χ j * v) (fun i => partialDeriv i (χ j) * v + χ j * D i)) :
    Approximable Ω v D := by
  classical
  unfold Approximable at ha
  choose u hu hv hd using ha
  have hsum {f : ι → ℕ → Space → ℝ} {g : ι → Space → ℝ} {r : Space → ℝ}
      (ht : ∀ j, Tendsto (fun n => eLpNorm (f j n - g j) 2 (volume.restrict Ω)) atTop (𝓝 0))
      (hr : ∀ x ∈ Ω, ∑ j, g j x = r x) :
      Tendsto (fun n => eLpNorm ((∑ j, f j n) - r) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
    have hl := tendsto_finsetSum Finset.univ fun j _ => ht j
    simp only [Finset.sum_const_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le) ?_
    intro n
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_sum_le (by norm_num))
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib, hr x hx]
  have hdiff (i : Fin 3) (a : ι → Space → ℝ) (ha : ∀ j, ContDiff ℝ ∞ (a j)) :
      partialDeriv i (∑ j, a j) = ∑ j, partialDeriv i (a j) := by
    funext x
    simp only [partialDeriv, fderiv_sum (fun j _ => (ha j).differentiable (by simp) x),
      Finset.sum_apply, sum_apply]
  refine ⟨fun n => ∑ j, u j n, fun n => ⟨?_, ?_, subset_univ _⟩, hsum hv ?_, ?_⟩
  · change ContDiff ℝ ∞ (∑ j, u j n)
    rw [show (∑ j, u j n) = fun x => ∑ j, u j n x by ext; simp]
    exact ContDiff.sum fun j _ => (hu j n).1
  · suffices ∀ s : Finset ι, HasCompactSupport (∑ j ∈ s, u j n) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp [HasCompactSupport, tsupport]
    | @insert j s hj ih => rw [Finset.sum_insert hj]; exact (hu j n).2.1.add ih
  · intro x hx
    simp only [Pi.mul_apply, ← Finset.sum_mul, h1 x hx, one_mul]
  · intro i
    simp_rw [hdiff i _ (fun j => (hu j _).1)]
    apply hsum (fun j => hd j i)
    intro x hx
    have he : (∑ j, χ j) =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [ho.mem_nhds hx] with y hy
      simpa only [Finset.sum_apply] using h1 y hy
    have hzero : ∑ j, partialDeriv i (χ j) x = 0 := by
      rw [← Finset.sum_apply, ← hdiff i χ hχ, partialDeriv, he.fderiv_eq]
      simp
    simp only [Pi.mul_apply, Pi.add_apply, Finset.sum_add_distrib, ← Finset.sum_mul, h1 x hx,
      hzero, zero_mul, zero_add, one_mul]

/-- On a smooth bounded tissue domain, a square integrable function and its square integrable
weak partials are simultaneous `L²` limits of restrictions of compactly supported smooth functions
on the ambient space and of their respective partials. -/
public theorem spatial_density (hΩ : IsSmoothBoundedDomain Ω) (hv : MemLp v 2 (volume.restrict Ω))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (D i)) :
    ∃ u : ℕ → Space → ℝ, (∀ n, IsTestFunctionOn univ (u n)) ∧
      Tendsto (fun n => eLpNorm (u n - v) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (partialDeriv i (u n) - D i) 2 (volume.restrict Ω))
        atTop (𝓝 0) := by
  obtain ⟨ρ, hρ, rfl, _⟩ := hΩ.exists_definingFunction
  have ho := isOpen_lt hρ.continuous (continuous_const (y := (0 : ℝ)))
  obtain ⟨ι, _, U, hU, hi⟩ := inward_cover hΩ
  obtain ⟨χ, _, hs, h1⟩ := testFunction_partitionOfUnity hΩ.isBounded.isCompact_closure hU
  apply sum_approx ho (χ := fun j => χ j) (fun j => (χ j).contDiff)
    (fun x hx => h1 x (subset_closure hx))
  intro j
  obtain ⟨a, r, hr, hj⟩ := hi j
  exact local_approx ho hr hj hv hD ⟨(χ j).contDiff, (χ j).hasCompactSupport, hs j⟩

-- The fourth power of the radial parameter absorbs the three-dimensional Jacobian.
private def rayAverage (g : Space → ℝ) (V : Set Space) (x : Space) (t : ℝ) : ℝ :=
  t ^ 3 * ∫ w in V, g (x + t ^ 4 • w)

private def rayLoad (u : Space → ℝ) (R : ℝ) (x : Space) : ℝ :=
  4 * R * (|u x| + ∑ i : Fin 3, |partialDeriv i u x|)

private theorem ray_estimate {u : Space → ℝ} (hu : ContDiff ℝ ∞ u) (x w : Space)
    {R : ℝ} (hR : 1 ≤ R) (hw : ‖w‖ ≤ R) :
    |u x| ≤ ∫ t in Icc (0 : ℝ) 1, t ^ 3 * rayLoad u R (x + t ^ 4 • w) := by
  let y := fun t : ℝ => x + t ^ 4 • w
  let D := fun t : ℝ => 4 * t ^ 3 * u (y t) -
    (1 - t ^ 4) * (4 * t ^ 3 * fderiv ℝ u (y t) w)
  have hD (t : ℝ) : HasDerivAt (fun s => (s ^ 4 - 1) * u (y s)) (D t) t := by
    have hpow : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by
      have hh := (hasDerivAt_id' t).pow 4
      norm_num at hh
      exact hh
    have hd := (hu.differentiable (by simp) (y t)).hasFDerivAt.comp_hasDerivAt t
      ((hpow.smul_const w).const_add x)
    refine ((hpow.sub_const 1).mul hd).congr_deriv ?_
    simp only [D, y, Function.comp_apply, map_smul, smul_eq_mul]
    ring
  have hc : Continuous D := by
    have hd := hu.continuous_fderiv (by simp)
    have h := hu.continuous
    unfold D y
    fun_prop
  have he : (∫ t in Icc (0 : ℝ) 1, D t) = u x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
        (hc.intervalIntegrable 0 1)]
    simp [y]
  have hd (i : Fin 3) : Continuous (partialDeriv i u) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc' : Continuous (fun t : ℝ => t ^ 3 * rayLoad u R (y t)) := by
    have := hu.continuous
    unfold rayLoad y
    fun_prop
  refine (show |u x| ≤ ∫ t in Icc (0 : ℝ) 1, ‖D t‖ by
    rw [← Real.norm_eq_abs, ← he]; exact norm_integral_le_integral_norm D).trans ?_
  apply setIntegral_mono_on (hc.norm.continuousOn.integrableOn_compact isCompact_Icc)
    (hc'.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
  intro t ht
  have hew : ∑ i : Fin 3, w i • EuclideanSpace.single i (1 : ℝ) = w := by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
  have hsp : ‖fderiv ℝ u (y t) w‖ ≤ R * ∑ i, |partialDeriv i u (y t)| := by
    rw [← hew, map_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le w i).trans hw) (norm_nonneg _)
  have ht₀ := ht.1
  have ht₁ := pow_le_one₀ ht₀ ht.2 (n := 4)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ 4 * t ^ 3 by positivity), norm_mul,
    Real.norm_of_nonneg (sub_nonneg.mpr ht₁), norm_mul,
    Real.norm_of_nonneg (show 0 ≤ 4 * t ^ 3 by positivity), Real.norm_eq_abs]
  calc
    _ ≤ 4 * t ^ 3 * (R * |u (y t)|) + 1 * (4 * t ^ 3 *
          (R * ∑ i, |partialDeriv i u (y t)|)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) hR)
        (by positivity)) (mul_le_mul (sub_le_self _ (by positivity))
          (mul_le_mul_of_nonneg_left hsp (by positivity)) (by positivity) zero_le_one)
    _ = _ := by unfold rayLoad y; ring

private theorem square_average {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real univ * ∫ x, f x ^ 2 ∂μ := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (μ := μ) (f := fun _ => (1 : ℝ)) (g := f) (memLp_const 1) (by norm_num; exact hf)
  simp only [norm_one, one_mul, one_pow, integral_const, smul_eq_mul, mul_one,
    Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at h
  have hle := (norm_integral_le_integral_norm (μ := μ) f).trans h
  rw [Real.norm_eq_abs] at hle
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt measureReal_nonneg,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq

private theorem ray_average_bound {P V : Set Space} (hp : Bornology.IsBounded P)
    (hpm : MeasurableSet P) (hv : IsCompact V) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {g : Space → ℝ} (hg : Continuous g) {t : ℝ} (ht : 0 < t)
    (hi : ∀ x ∈ P, ∀ w ∈ V, x + t ^ 4 • w ∈ Ω) :
    (∫ x in P, rayAverage g V x t ^ 4) ≤ volume.real V ^ 3 * (∫ x in Ω, g x ^ 2) ^ 2 := by
  let G := fun x w : Space => g (x + t ^ 4 • w) ^ 2
  let F := fun x => ∫ w in V, G x w
  let I := ∫ x in Ω, g x ^ 2
  let q := Ω.indicator (fun x => g x ^ 2)
  have hq : Integrable q := (((hg.pow 2).continuousOn.integrableOn_compact
    hb.isCompact_closure).mono_set subset_closure).integrable_indicator ho.measurableSet
  have hq₀ (x) : 0 ≤ q x := indicator_nonneg (fun x _ => sq_nonneg _) _
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hqI : (∫ x, q x) = I := integral_indicator ho.measurableSet
  have hG : Continuous (Function.uncurry G) := by unfold Function.uncurry G; fun_prop
  have hF : Continuous F := continuous_parametric_integral_of_continuous hG hv
  have hF₀ (x) : 0 ≤ F x := integral_nonneg fun _ => sq_nonneg _
  have hF₁ : (∫ x in P, F x) ≤ volume.real V * I := by
    have hiG : Integrable (Function.uncurry G) ((volume.restrict P).prod (volume.restrict V)) := by
      rw [Measure.prod_restrict]
      exact (hG.continuousOn.integrableOn_compact (hp.isCompact_closure.prod hv)).mono_set
        (prod_mono subset_closure Subset.rfl)
    unfold F
    rw [integral_integral_swap hiG, ← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on hiG.integral_prod_right (integrableOn_const hv.measure_lt_top.ne)
      hv.measurableSet
    intro w hw
    calc
      _ = ∫ x in P, q (x + t ^ 4 • w) := setIntegral_congr_fun hpm (fun x hx =>
        (indicator_of_mem (hi x hx w hw) _).symm)
      _ ≤ ∫ x, q (x + t ^ 4 • w) := setIntegral_le_integral (hq.comp_add_right _)
        (.of_forall fun _ => hq₀ _)
      _ = I := (integral_add_right_eq_self q _).trans hqI
  have hF₂ (x) (hx : x ∈ P) : t ^ 12 * F x ≤ I := by
    have hq' := (integrable_comp_smul_iff volume (fun z => q (x + z))
      (pow_ne_zero 4 ht.ne')).mpr (hq.comp_add_left x)
    have hle : F x ≤ (t ^ 12)⁻¹ * I := by
      calc
        _ = ∫ w in V, q (x + t ^ 4 • w) := setIntegral_congr_fun hv.measurableSet
          (fun w hw => (indicator_of_mem (hi x hx w hw) _).symm)
        _ ≤ ∫ w, q (x + t ^ 4 • w) := setIntegral_le_integral hq' (.of_forall fun _ => hq₀ _)
        _ = _ := by
          rw [Measure.integral_comp_smul_of_nonneg volume (fun z => q (x + z)) _
            (hR := by positivity), integral_add_left_eq_self, hqI,
            finrank_euclideanSpace_fin, smul_eq_mul, ← pow_mul]
    exact (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < t ^ 12)).mp hle
  have hcont : Continuous (fun x => rayAverage g V x t) := by
    apply continuous_const.mul
    exact continuous_parametric_integral_of_continuous
      (f := fun x w => g (x + t ^ 4 • w)) (by unfold Function.uncurry; fun_prop) hv
  have hmass : 0 ≤ volume.real V := measureReal_nonneg
  calc
    _ ≤ ∫ x in P, (volume.real V ^ 2 * I) * F x := by
      apply setIntegral_mono_on
        (((hcont.pow 4).continuousOn.integrableOn_compact hp.isCompact_closure).mono_set
          subset_closure)
        (((continuous_const.mul hF).continuousOn.integrableOn_compact hp.isCompact_closure).mono_set
          subset_closure) hpm
      intro x hx
      have : IsFiniteMeasure (volume.restrict V) :=
        isFiniteMeasure_restrict.mpr hv.measure_lt_top.ne
      have hc : Continuous (fun w => g (x + t ^ 4 • w)) := by fun_prop
      have hsq := square_average ((memLp_two_iff_integrable_sq
        (μ := volume.restrict V) hc.aestronglyMeasurable).mpr
          ((hc.pow 2).continuousOn.integrableOn_compact hv))
      rw [measureReal_restrict_apply_univ] at hsq
      calc
        _ = t ^ 12 * ((∫ w in V, g (x + t ^ 4 • w)) ^ 2) ^ 2 := by
          simp only [Pi.pow_apply, rayAverage]
          ring
        _ ≤ t ^ 12 * (volume.real V * F x) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hsq 2) (by positivity)
        _ = (volume.real V ^ 2 * (t ^ 12 * F x)) * F x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hF₂ x hx) (sq_nonneg _)) (hF₀ x)
    _ = _ := integral_const_mul _ _
    _ ≤ volume.real V ^ 2 * I * (volume.real V * I) :=
      mul_le_mul_of_nonneg_left hF₁ (by positivity)
    _ = _ := by unfold I; ring

private theorem ray_patch {P V : Set Space} (hp : Bornology.IsBounded P)
    (hpm : MeasurableSet P) (hv : IsCompact V) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {g : Space → ℝ} (hg : Continuous g) {u : Space → ℝ} (hu : Continuous u)
    (hi : ∀ x ∈ P, ∀ w ∈ V, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ Ω)
    (huv : ∀ x ∈ P, ∀ w ∈ V, |u x| ≤ ∫ t in Icc (0 : ℝ) 1, t ^ 3 * g (x + t ^ 4 • w)) :
    volume.real V ^ 4 * (∫ x in P, u x ^ 4) ≤ volume.real V ^ 3 * (∫ x in Ω, g x ^ 2) ^ 2 := by
  let J := Icc (0 : ℝ) 1
  have hJ : IsCompact J := isCompact_Icc
  have h1 : volume.real J = 1 := by simp [J, Real.volume_real_Icc]
  have hV : 0 ≤ volume.real V := measureReal_nonneg
  let A := rayAverage g V
  have hA : Continuous (Function.uncurry A) := by
    apply (continuous_snd.pow 3).mul
    exact continuous_parametric_integral_of_continuous
      (f := fun z : Space × ℝ => fun w => g (z.1 + z.2 ^ 4 • w))
      (by unfold Function.uncurry; fun_prop) hv
  have hint : Integrable (Function.uncurry (fun x t => A x t ^ 4))
      ((volume.restrict P).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict]
    exact ((hA.pow 4).continuousOn.integrableOn_compact (hp.isCompact_closure.prod hJ)).mono_set
      (prod_mono subset_closure Subset.rfl)
  have hpt (x) (hx : x ∈ P) : volume.real V * |u x| ≤ ∫ t in J, A x t := by
    have hc : Continuous (Function.uncurry (fun w t => t ^ 3 * g (x + t ^ 4 • w))) := by
      unfold Function.uncurry
      fun_prop
    have hI : Integrable (Function.uncurry (fun w t => t ^ 3 * g (x + t ^ 4 • w)))
        ((volume.restrict V).prod (volume.restrict J)) := by
      rw [Measure.prod_restrict]
      exact hc.continuousOn.integrableOn_compact (hv.prod hJ)
    rw [← smul_eq_mul, ← setIntegral_const]
    refine (setIntegral_mono_on (integrableOn_const hv.measure_lt_top.ne)
      hI.integral_prod_left hv.measurableSet (huv x hx)).trans_eq ?_
    simp only [Function.uncurry_apply_pair]
    rw [integral_integral_swap hI]
    simp only [A, rayAverage, integral_const_mul]
  have hsq (f : ℝ → ℝ) (hf : Continuous f) : (∫ t in J, f t) ^ 2 ≤ ∫ t in J, f t ^ 2 := by
    have : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.mpr hJ.measure_lt_top.ne
    have h := square_average ((memLp_two_iff_integrable_sq
      (μ := volume.restrict J) hf.aestronglyMeasurable).mpr
        ((hf.pow 2).continuousOn.integrableOn_compact hJ))
    rwa [measureReal_restrict_apply_univ, h1, one_mul] at h
  calc
    _ = ∫ x in P, volume.real V ^ 4 * u x ^ 4 := (integral_const_mul _ _).symm
    _ ≤ ∫ x in P, ∫ t in J, A x t ^ 4 := by
      apply setIntegral_mono_on (((hu.pow 4).continuousOn.integrableOn_compact
        hp.isCompact_closure).mono_set subset_closure |>.const_mul _) hint.integral_prod_left hpm
      intro x hx
      simp only [Pi.pow_apply, Function.uncurry_apply_pair]
      have hc : Continuous (A x) := hA.comp (continuous_const.prodMk continuous_id)
      calc
        _ = (volume.real V * |u x|) ^ 4 := by rw [mul_pow, Even.pow_abs (by decide : Even 4)]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (hpt x hx) 4
        _ = ((∫ t in J, A x t) ^ 2) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (hsq (A x) hc) 2
        _ ≤ _ := by
          have he (t : ℝ) : (A x t ^ 2) ^ 2 = A x t ^ 4 := by ring
          exact (hsq (fun t => A x t ^ 2) (hc.pow 2)).trans_eq
            (integral_congr_ae (.of_forall he))
    _ = ∫ t in J, ∫ x in P, A x t ^ 4 := integral_integral_swap hint
    _ ≤ ∫ _ in J, volume.real V ^ 3 * (∫ x in Ω, g x ^ 2) ^ 2 := by
      rw [show J = Icc (0 : ℝ) 1 from rfl, integral_Icc_eq_integral_Ioc,
        integral_Icc_eq_integral_Ioc]
      apply setIntegral_mono_on (IntegrableOn.mono_set hint.integral_prod_right Ioc_subset_Icc_self)
        (integrableOn_const (measure_Ioc_lt_top (a := (0 : ℝ)) (b := 1)).ne) measurableSet_Ioc
      intro t ht
      exact ray_average_bound hp hpm hv ho hb hg ht.1 (fun x hx w hw =>
        hi x hx w hw _ ⟨pow_pos ht.1 _, pow_le_one₀ ht.1.le ht.2⟩)
    _ = _ := by rw [setIntegral_const, h1, one_smul]

private theorem ray_load_bound {u : Space → ℝ} (hu : ContDiff ℝ ∞ u)
    (hb : Bornology.IsBounded Ω) (R : ℝ) :
    (∫ x in Ω, rayLoad u R x ^ 2) ≤ 64 * R ^ 2 * (lpNorm u 2 (volume.restrict Ω) ^ 2 +
      ∑ i, lpNorm (partialDeriv i u) 2 (volume.restrict Ω) ^ 2) := by
  have hd (i : Fin 3) : Continuous (partialDeriv i u) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : Continuous (rayLoad u R) := by
    have := hu.continuous
    unfold rayLoad
    fun_prop
  have hint {v : Space → ℝ} (h : Continuous v) : IntegrableOn v Ω :=
    (h.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have he {v : Space → ℝ} (h : Continuous v) :
      lpNorm v 2 (volume.restrict Ω) ^ 2 = ∫ x in Ω, v x ^ 2 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, ← one_div,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg (f := fun x => v x ^ 2) fun _ =>
        sq_nonneg _)]
  calc
    _ ≤ ∫ x in Ω, 64 * R ^ 2 * (u x ^ 2 + ∑ i, partialDeriv i u x ^ 2) := by
      apply integral_mono (hint (hc.pow 2)) (hint (by have := hu.continuous; fun_prop))
      intro x
      have ht (a b c d : ℝ) : (|a| + (|b| + |c| + |d|)) ^ 2 ≤
          4 * (a ^ 2 + (b ^ 2 + c ^ 2 + d ^ 2)) := by
        nlinarith [sq_nonneg (|a| - |b|), sq_nonneg (|a| - |c|), sq_nonneg (|a| - |d|),
          sq_nonneg (|b| - |c|), sq_nonneg (|b| - |d|), sq_nonneg (|c| - |d|),
          sq_abs a, sq_abs b, sq_abs c, sq_abs d]
      simp only [Pi.pow_apply, rayLoad, Fin.sum_univ_three]
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left (ht _ _ _ _) (sq_nonneg _)).trans_eq ?_
      ring
    _ = _ := by
      have hU : IntegrableOn (fun x => u x ^ 2) Ω := hint (hu.continuous.pow 2)
      have hD (i : Fin 3) : IntegrableOn (fun x => partialDeriv i u x ^ 2) Ω :=
        hint ((hd i).pow 2)
      rw [integral_const_mul, integral_add hU (integrable_finsetSum _ (fun i _ => hD i)),
        integral_finsetSum _ (fun i _ => hD i), he hu.continuous]
      simp_rw [he (hd _)]

private theorem smooth_estimate (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ u : Space → ℝ, IsTestFunctionOn univ u →
      lpNorm u 4 (volume.restrict Ω) ^ 2 ≤ S * (lpNorm u 2 (volume.restrict Ω) ^ 2 +
        ∑ i, lpNorm (partialDeriv i u) 2 (volume.restrict Ω) ^ 2) := by
  classical
  obtain ⟨ι, _, U, hcover, hcone⟩ := inward_cover hΩ
  choose a r hr hi using hcone
  let V := fun j => closedBall (a j) (r j / 2)
  let P := fun j => Ω ∩ (U j : Set Space)
  let R := fun j => 1 + (‖a j‖ + r j)
  let m := fun j => volume.real (V j)
  let C := fun j => (64 * R j ^ 2) ^ 2 / m j
  have hv (j) : IsCompact (V j) := isCompact_closedBall _ _
  have hm (j) : 0 < m j := ENNReal.toReal_pos
    (((isOpen_ball.measure_pos volume (nonempty_ball.mpr (half_pos (hr j)))).trans_le
      (measure_mono ball_subset_closedBall)).ne') (hv j).measure_lt_top.ne
  have hC (j) : 0 ≤ C j := div_nonneg (sq_nonneg _) (hm j).le
  have hsum : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => hC j
  have ho : IsOpen Ω := by
    obtain ⟨ρ, hρ, he, _⟩ := hΩ.exists_definingFunction
    rw [he]; exact isOpen_lt hρ.continuous continuous_const
  have hpm (j) : MeasurableSet (P j) := (ho.inter (U j).isOpen).measurableSet
  refine ⟨1 + ∑ j, C j, le_add_of_nonneg_right hsum, ?_⟩
  intro u hu
  let E := lpNorm u 2 (volume.restrict Ω) ^ 2 +
    ∑ i, lpNorm (partialDeriv i u) 2 (volume.restrict Ω) ^ 2
  have hE : 0 ≤ E := by unfold E; positivity
  have hlocal (j) : (∫ x in P j, u x ^ 4) ≤ C j * E ^ 2 := by
    have hR : 1 ≤ R j := le_add_of_nonneg_right (add_nonneg (norm_nonneg _) (hr j).le)
    have hd (i : Fin 3) : Continuous (partialDeriv i u) :=
      (hu.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hg : Continuous (rayLoad u (R j)) := by
      have := hu.1.continuous
      unfold rayLoad
      fun_prop
    have hsub : V j ⊆ ball (a j) (r j) := closedBall_subset_ball (half_lt_self (hr j))
    have hw (w) (hw : w ∈ V j) : ‖w‖ ≤ R j := by
      have hdist := dist_triangle w (a j) 0
      rw [dist_zero_right, dist_zero_right] at hdist
      unfold R
      linarith [mem_ball.mp (hsub hw)]
    have h := ray_patch (hΩ.isBounded.subset (inter_subset_left (t := (U j : Set Space))))
      (hpm j) (hv j) ho hΩ.isBounded hg hu.1.continuous
      (fun x hx w hw' => hi j x hx w (hsub hw'))
      (fun x _ w hw' => ray_estimate hu.1 x w hR (hw w hw'))
    apply le_of_mul_le_mul_left _ (pow_pos (hm j) 4)
    refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (integral_nonneg fun _ => sq_nonneg _) (ray_load_bound hu.1 hΩ.isBounded (R j)) 2)
      (pow_nonneg (hm j).le 3)).trans_eq ?_)
    change m j ^ 3 * (64 * R j ^ 2 * E) ^ 2 = m j ^ 4 * (C j * E ^ 2)
    unfold C
    have := hm j
    field_simp
  have hI : Integrable (fun x => u x ^ 4) :=
    (hu.1.continuous.pow 4).integrable_of_hasCompactSupport (by
      apply hu.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ (isClosed_tsupport _)
      intro x hx
      apply subset_tsupport
      intro hx'
      exact hx (by simp [hx']))
  have hbound : (∫ x in Ω, u x ^ 4) ≤ ∑ j, C j * E ^ 2 := by
    let F := fun j => (P j).indicator (fun x => u x ^ 4)
    have hf j : Integrable (F j) := hI.indicator (hpm j)
    rw [← integral_indicator ho.measurableSet]
    calc
      _ ≤ ∫ x, ∑ j, F j x := by
        apply integral_mono (hI.indicator ho.measurableSet) (integrable_finsetSum _ fun j _ => hf j)
        intro x
        have hn (j) (_ : j ∈ Finset.univ) : 0 ≤ F j x :=
          indicator_nonneg (fun _ _ => by positivity) _
        by_cases hx : x ∈ Ω
        · obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover (subset_closure hx))
          rw [indicator_of_mem hx]
          have hfx : F j x = u x ^ 4 := indicator_of_mem (show x ∈ P j from ⟨hx, hj⟩)
            (fun y => u y ^ 4)
          exact hfx.ge.trans (Finset.single_le_sum hn (Finset.mem_univ j))
        · rw [indicator_of_notMem hx]; exact Finset.sum_nonneg hn
      _ ≤ _ := by
        rw [integral_finsetSum _ (fun j _ => hf j)]
        exact Finset.sum_le_sum fun j _ => (integral_indicator (hpm j)).le.trans (hlocal j)
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) hE)
  have hn : lpNorm u 4 (volume.restrict Ω) ^ 4 = ∫ x in Ω, u x ^ 4 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hu.1.continuous.aestronglyMeasurable]
    have he := Real.rpow_inv_natCast_pow (n := 4) (integral_nonneg (μ := volume.restrict Ω)
      (f := fun x => ‖u x‖ ^ 4) fun _ => by dsimp; positivity) (by decide)
    simpa only [Nat.cast_ofNat, ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs,
      Even.pow_abs (by decide : Even 4)] using he
  rw [← pow_mul, show 2 * 2 = (4 : ℕ) by decide, hn, mul_pow]
  rw [← Finset.sum_mul] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (∑ j, C j)])
    (sq_nonneg E))

private theorem limit_estimate (hΩ : IsSmoothBoundedDomain Ω) {S : ℝ}
    (h : ∀ u : Space → ℝ, IsTestFunctionOn univ u →
      lpNorm u 4 (volume.restrict Ω) ^ 2 ≤ S * (lpNorm u 2 (volume.restrict Ω) ^ 2 +
        ∑ i, lpNorm (partialDeriv i u) 2 (volume.restrict Ω) ^ 2)) : SpatialEstimate Ω S := by
  intro v D hv hD
  obtain ⟨u, hu, hlim, hgrad⟩ := spatial_density hΩ hv hD
  let ν := volume.restrict Ω
  have hu' (n) (p : ℝ≥0∞) : MemLp (u n) p ν :=
    (hu n).1.continuous.memLp_of_hasCompactSupport (hu n).2.1
  have hd (i) (n) : MemLp (partialDeriv i (u n)) 2 ν :=
    (((hu n).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hu n).2.1.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_fderiv_apply_subset ℝ _))
  have normlim {a : ℕ → Space → ℝ} {b : Space → ℝ} (ha : ∀ n, MemLp (a n) 2 ν)
      (hb : MemLp b 2 ν) (hl : Tendsto (fun n => eLpNorm (a n - b) 2 ν) atTop (𝓝 0)) :
      Tendsto (fun n => lpNorm (a n) 2 ν ^ 2) atTop (𝓝 (lpNorm b 2 ν ^ 2)) := by
    have hh := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' a ha b hb).mpr hl).norm.pow 2
    simpa only [Lp.norm_toLp, toReal_eLpNorm] using hh
  let E (w : Space → ℝ) (d : Fin 3 → Space → ℝ) :=
    S * (lpNorm w 2 ν ^ 2 + ∑ i, lpNorm (d i) 2 ν ^ 2)
  have he : Tendsto (fun n => E (u n) (fun i => partialDeriv i (u n))) atTop (𝓝 (E v D)) := by
    apply Tendsto.const_mul
    apply (normlim (fun n => hu' n 2) hv hlim).add
    exact tendsto_finsetSum _ fun i _ => normlim (hd i) (hD i).1 (hgrad i)
  have he₀ : 0 ≤ E v D := ge_of_tendsto he
    (.of_forall fun n => (sq_nonneg _).trans (h _ (hu n)))
  obtain ⟨q, hq, hpt⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hlim).exists_seq_tendsto_ae
  have hl := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 4)
    (fun n => (hu' (q n) 4).aestronglyMeasurable) v hv.aestronglyMeasurable hpt
  have hle : eLpNorm v 4 ν ≤ ENNReal.ofReal (Real.sqrt (E v D)) := by
    refine hl.trans (liminf_le_of_le (by isBoundedDefault) ?_)
    intro b hb
    apply ge_of_tendsto (ENNReal.tendsto_ofReal (he.sqrt.comp hq.tendsto_atTop))
    filter_upwards [hb] with n hn
    apply hn.trans
    rw [← ofReal_lpNorm (hu' (q n) 4)]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (h _ (hu _)))
  refine ⟨hle.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [toReal_eLpNorm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hreal
  exact (pow_le_pow_left₀ lpNorm_nonneg hreal 2).trans_eq (Real.sq_sqrt he₀)

/-- Every smooth bounded tissue domain has a squared `H¹` to `L⁴` estimate with constant
at least one. -/
public theorem spatial_estimate (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ S : ℝ, 1 ≤ S ∧ SpatialEstimate Ω S := by
  obtain ⟨S, hs, h⟩ := smooth_estimate hΩ
  exact ⟨S, hs, limit_estimate hΩ h⟩

private theorem weak_smooth_comp {u : Space → ℝ} (hu : ContDiff ℝ ∞ u)
    {F G : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (G t) t) (hG : Continuous G) (i : Fin 3) :
    IsWeakPartialDerivOn Ω i (F ∘ u) (fun x => G (u x) * partialDeriv i u x) := by
  intro ψ hψ
  let e : Space := EuclideanSpace.single i 1
  have hd (x) := (hF _).comp_hasFDerivAt x (hu.differentiable (by simp) x).hasFDerivAt
  have hc : Continuous (F ∘ u) := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hpart (x) : fderiv ℝ (F ∘ u) x e = G (u x) * partialDeriv i u x := by
    rw [(hd x).fderiv]; rfl
  have hdc : Continuous (fun x => fderiv ℝ (F ∘ u) x e) := by
    simp_rw [hpart]
    exact (hG.comp hu.continuous).mul ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hpc : Continuous (fun x => fderiv ℝ ψ x e) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hps : HasCompactSupport (fun x => fderiv ℝ ψ x e) :=
    hψ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ _)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := F ∘ u) (g := ψ) (v := e)
    ((hdc.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    ((hc.mul hpc).integrable_of_hasCompactSupport hps.mul_left)
    ((hc.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    (fun x _ => (hd x).differentiableAt) (fun x _ => hψ.1.differentiable (by simp) x)
  simp_rw [hpart] at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [partialDeriv, fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport ψ from
        fun h => hx (hψ.2.2 h))]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ψ from fun h => hx (hψ.2.2 h)),
        mul_zero])]
  exact h

private theorem weak_comp (hΩ : IsSmoothBoundedDomain Ω) (hv : MemLp v 2 (volume.restrict Ω))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (D i))
    {F G : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (G t) t) (hG : Continuous G)
    (hb : ∀ t, ‖G t‖ ≤ 1) (i : Fin 3) :
    IsWeakPartialDerivOn Ω i (F ∘ v) (fun x => G (v x) * D i x) := by
  intro ψ hψ
  let μ := volume.restrict Ω
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hp : MemLp ψ 2 μ := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  have hd : MemLp (partialDeriv i ψ) 2 μ :=
    ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hψ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ _))
  obtain ⟨u, hu, hlim, hgrad⟩ := spatial_density hΩ hv hD
  obtain ⟨q, hq, hpt⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hlim).exists_seq_tendsto_ae
  have hlip : LipschitzWith 1 F := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun t => (hF t).differentiableAt)
    intro t
    rw [(hF t).deriv]
    exact_mod_cast hb t
  have small {a : ℕ → Space → ℝ} {b : Space → ℝ} (ha : ∀ n, MemLp (a n) 2 μ)
      (hl : Tendsto (fun n => eLpNorm (a n) 2 μ) atTop (𝓝 0)) (hb : MemLp b 2 μ)
      {f : ℕ → Space → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
      (hle : ∀ n x, ‖f n x‖ ≤ ‖a n x‖ * ‖b x‖) :
      Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0) := by
    have hbound (n) : eLpNorm (f n) 1 μ ≤ eLpNorm (a n) 2 μ * eLpNorm b 2 μ := by
      refine (eLpNorm_mono_ae (hf n) (g := a n • b) (.of_forall fun x => ?_)).trans
        (eLpNorm_smul_le_mul_eLpNorm (ha n).aestronglyMeasurable hb.aestronglyMeasurable)
      change ‖f n x‖ ≤ ‖a n x * b x‖
      rw [norm_mul]
      exact hle n x
    have hi (n) : Integrable (f n) μ := memLp_one_iff_integrable.mp ((hbound n).trans_lt
      (ENNReal.mul_lt_top (ha n).eLpNorm_lt_top hb.eLpNorm_lt_top))
    have ht := ENNReal.Tendsto.mul_const hl (.inr hb.eLpNorm_ne_top)
    rw [zero_mul] at ht
    have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) hbound
    simpa only [Pi.zero_apply, integral_zero] using tendsto_integral_of_L1' (0 : Space → ℝ)
      (.of_forall hi) (by simpa only [sub_zero] using hh)
  have hu₂ n : MemLp (u n) 2 μ :=
    (hu n).1.continuous.memLp_of_hasCompactSupport (hu n).2.1
  have hdu n : MemLp (partialDeriv i (u n)) 2 μ :=
    (((hu n).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hu n).2.1.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_fderiv_apply_subset ℝ _))
  have hm (n) := hlip.continuous.comp_aestronglyMeasurable (hu₂ n).aestronglyMeasurable
  have hm' := hlip.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable
  have hi : MemLp (F ∘ v) 2 μ := by
    refine ((memLp_const (F 0)).norm.add hv.norm).mono hm' (.of_forall fun x => ?_)
    change ‖F (v x)‖ ≤ ‖‖F 0‖ + ‖v x‖‖
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hl := hlip.norm_sub_le (v x) 0
    simp only [NNReal.coe_one, one_mul, sub_zero] at hl
    exact (norm_le_norm_sub_add (F (v x)) (F 0)).trans (by linarith)
  have hleft := small (fun n => (hu₂ (q n)).sub hv) (hlim.comp hq.tendsto_atTop) hd
    (f := fun n x => (F (u (q n) x) - F (v x)) * partialDeriv i ψ x)
    (fun n => ((hm (q n)).sub hm').mul hd.aestronglyMeasurable) (by
      intro n x
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa using hlip.norm_sub_le (u (q n) x) (v x))
  have hg n := hG.comp_aestronglyMeasurable (hu₂ (q n)).aestronglyMeasurable
  have hright := small (fun n => (hdu (q n)).sub (hD i).1) ((hgrad i).comp hq.tendsto_atTop) hp
    (f := fun n x => G (u (q n) x) * (partialDeriv i (u (q n)) x - D i x) * ψ x)
    (fun n => ((hg n).mul ((hdu (q n)).sub (hD i).1).aestronglyMeasurable).mul
      hp.aestronglyMeasurable) (by
      intro n x
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hb _))
        (norm_nonneg _))
  have hdψ : Integrable (fun x => D i x * ψ x) μ := (hD i).1.integrable_mul hp
  have hdom (n) (x) : ‖G (u (q n) x) * D i x * ψ x‖ ≤ ‖D i x * ψ x‖ := by
    rw [mul_assoc, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _)
  have hmeas (n) := ((hg n).mul (hD i).1.aestronglyMeasurable).mul hp.aestronglyMeasurable
  have hmain : Tendsto (fun n => ∫ x, G (u (q n) x) * D i x * ψ x ∂μ) atTop
      (𝓝 (∫ x, G (v x) * D i x * ψ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖D i x * ψ x‖) hmeas
      hdψ.norm (fun n => .of_forall (hdom n)) ?_
    filter_upwards [hpt] with x hx
    exact (((hG.tendsto _).comp hx).mul_const _).mul_const _
  have hfinal := hleft.add (hright.add hmain)
  rw [zero_add, zero_add] at hfinal
  have heq : ∀ n, (∫ x, (F (u (q n) x) - F (v x)) * partialDeriv i ψ x ∂μ) +
      ((∫ x, G (u (q n) x) * (partialDeriv i (u (q n)) x - D i x) * ψ x ∂μ) +
      ∫ x, G (u (q n) x) * D i x * ψ x ∂μ) = -(∫ x, F (v x) * partialDeriv i ψ x ∂μ) := by
    intro n
    have h0 := weak_smooth_comp (Ω := Ω) (hu (q n)).1 hF hG i ψ hψ
    have hG' : MemLp (G ∘ u (q n)) ⊤ μ := MemLp.of_bound (hg n) 1 (.of_forall fun x => hb _)
    have hFc := hlip.continuous.comp (hu (q n)).1.continuous
    have hi₁ : Integrable (fun x => F (u (q n) x) * partialDeriv i ψ x) μ :=
      (show MemLp (F ∘ u (q n)) 2 μ from
        (memLp_two_iff_integrable_sq hFc.aestronglyMeasurable).mpr
          (((hFc.pow 2).continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
            subset_closure)).integrable_mul hd
    have hi₂ : Integrable (fun x => F (v x) * partialDeriv i ψ x) μ := hi.integrable_mul hd
    have hi₃ : Integrable (fun x => G (u (q n) x) * partialDeriv i (u (q n)) x * ψ x) μ :=
      (hG'.mul (r := 2) (hdu (q n))).integrable_mul hp
    have hi₄ : Integrable (fun x => G (u (q n) x) * D i x * ψ x) μ :=
      (hG'.mul (r := 2) (hD i).1).integrable_mul hp
    simp_rw [mul_sub, sub_mul]
    rw [integral_sub hi₁ hi₂, integral_sub hi₃ hi₄, sub_add_cancel]
    change (∫ x, F (u (q n) x) * partialDeriv i ψ x ∂μ) =
      -(∫ x, G (u (q n) x) * partialDeriv i (u (q n)) x * ψ x ∂μ) at h0
    linarith
  have hx := tendsto_nhds_unique ((tendsto_const_nhds (x :=
    -(∫ x, F (v x) * partialDeriv i ψ x ∂μ))).congr' (.of_forall fun n => (heq n).symm)) hfinal
  exact (neg_neg _).symm.trans (congrArg Neg.neg hx)

private theorem truncation_ramps (k : ℝ) :
    ∃ F G : ℕ → ℝ → ℝ, (∀ n t, HasDerivAt (F n) (G n t) t) ∧ (∀ n, Continuous (G n)) ∧
      (∀ n t, ‖G n t‖ ≤ 1) ∧ (∀ n t, ‖F n t‖ ≤ |t - k|) ∧
      (∀ t, Tendsto (fun n => F n t) atTop (𝓝 (max (t - k) 0))) ∧
      ∀ t, Tendsto (fun n => G n t) atTop (𝓝 (if k < t then 1 else 0)) := by
  let G := fun (n : ℕ) (t : ℝ) => Real.smoothTransition (n * (t - k))
  let F := fun n t => ∫ x in k..t, G n x
  have hc (n) : Continuous (G n) := Real.smoothTransition.continuous.comp (by fun_prop)
  have hb (n t) : ‖G n t‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hlim (t : ℝ) : Tendsto (fun n => G n t) atTop (𝓝 (if k < t then 1 else 0)) := by
    split_ifs with h
    · have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr h)
      apply tendsto_const_nhds.congr'
      filter_upwards [hh.eventually (eventually_ge_atTop 1)] with n hn
      exact (Real.smoothTransition.one_of_one_le hn).symm
    · apply tendsto_const_nhds.congr'
      exact .of_forall fun n => (Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr (not_lt.mp h)))).symm
  refine ⟨F, G, fun n t => intervalIntegral.integral_hasDerivAt_right
    ((hc n).intervalIntegrable _ _) ((hc n).stronglyMeasurableAtFilter _ _) (hc n).continuousAt,
    hc, hb, ?_, ?_, hlim⟩
  · intro n t
    simpa only [one_mul] using intervalIntegral.norm_integral_le_of_norm_le_const (a := k)
      (b := t) (f := G n) (fun x _ => hb n x)
  intro t
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := k) (b := t) (F := G) (f := fun x => if k < x then (1 : ℝ) else 0)
    (fun _ => 1) (.of_forall fun n => (hc n).aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun x _ => hb n x) intervalIntegrable_const
    (.of_forall fun x _ => hlim x)
  suffices he : (∫ x in k..t, if k < x then (1 : ℝ) else 0) = max (t - k) 0 by
    rw [he] at h
    exact h
  rcases le_total k t with ht | ht
  · rw [intervalIntegral.integral_of_le ht, max_eq_left (sub_nonneg.mpr ht)]
    have he : (∫ x in Ioc k t, if k < x then (1 : ℝ) else 0) = ∫ _ in Ioc k t, (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun _ hx => ite_eq_left hx.1
    rw [he, setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr ht),
      smul_eq_mul, mul_one]
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht,
      max_eq_right (sub_nonpos.mpr ht)]
    have he : (∫ x in Ioc t k, if k < x then (1 : ℝ) else 0) = ∫ _ in Ioc t k, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun _ hx => ite_eq_right (not_lt.mpr hx.2)
    simp [he]

/-- On a smooth bounded tissue domain, truncating an `H¹` function above a real level produces
an `H¹` function with weak partials equal to the original partials on the strict superlevel set
and zero elsewhere. -/
public theorem spatial_truncate (hΩ : IsSmoothBoundedDomain Ω) (hv : MemLp v 2 (volume.restrict Ω))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (D i)) (k : ℝ) :
    MemLp (fun x => max (v x - k) 0) 2 (volume.restrict Ω) ∧
      ∀ i, MemLp ({x | k < v x}.indicator (D i)) 2 (volume.restrict Ω) ∧
        IsWeakPartialDerivOn Ω i (fun x => max (v x - k) 0) ({x | k < v x}.indicator (D i)) := by
  let μ := volume.restrict Ω
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hk := hv.sub (memLp_const (μ := μ) k)
  constructor
  · refine hk.mono ((hv.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
      aestronglyMeasurable_const) (.of_forall fun x => ?_)
    change ‖max (v x - k) 0‖ ≤ ‖v x - k‖
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  intro i
  refine ⟨(hD i).1.indicator (hv.aemeasurable.nullMeasurable measurableSet_Ioi), ?_⟩
  intro ψ hψ
  have hp : MemLp ψ 2 μ := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  have hd : MemLp (partialDeriv i ψ) 2 μ :=
    ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hψ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ _))
  obtain ⟨F, G, hF, hG, hG₁, hF₁, hf, hg⟩ := truncation_ramps k
  have hc (n) : Continuous (F n) := continuous_iff_continuousAt.mpr fun t => (hF n t).continuousAt
  have hl : Tendsto (fun n => ∫ x, (F n ∘ v) x * partialDeriv i ψ x ∂μ) atTop
      (𝓝 (∫ x, max (v x - k) 0 * partialDeriv i ψ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖(v x - k) * partialDeriv i ψ x‖)
      (fun n => ((hc n).comp_aestronglyMeasurable hv.aestronglyMeasurable).mul
        hd.aestronglyMeasurable) (hk.integrable_mul hd).norm ?_ (.of_forall fun _ =>
          (hf _).mul_const _)
    intro n
    filter_upwards with x
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hF₁ n _) (norm_nonneg _)
  have hr : Tendsto (fun n => ∫ x, G n (v x) * D i x * ψ x ∂μ) atTop
      (𝓝 (∫ x, {x | k < v x}.indicator (D i) x * ψ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖D i x * ψ x‖)
      (fun n => (((hG n).comp_aestronglyMeasurable hv.aestronglyMeasurable).mul
        (hD i).1.aestronglyMeasurable).mul hp.aestronglyMeasurable)
        ((hD i).1.integrable_mul hp).norm ?_ ?_
    · intro n
      filter_upwards with x
      rw [mul_assoc, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hG₁ n _)
    · filter_upwards with x
      have hh := ((hg (v x)).mul_const (D i x)).mul_const (ψ x)
      by_cases hx : k < v x <;> simpa [hx] using hh
  exact tendsto_nhds_unique (hl.congr' (.of_forall fun n =>
    weak_comp hΩ hv hD (hF n) (hG n) (hG₁ n) i ψ hψ)) hr.neg

end
end MathlibExt.Analysis.PDE.NeumannCylinder
