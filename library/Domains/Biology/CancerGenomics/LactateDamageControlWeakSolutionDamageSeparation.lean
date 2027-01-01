/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateDamageControl
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.MeasureTheory.Integral.YoungConvolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Strict separation of the damage from 0 and 1

This module proves `weakSolution_damage_separation`.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.LactateDamageControl
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.LactateDamageControlWanted

section Helpers

open Filter
open scoped Topology ENNReal NNReal ContDiff Convolution Manifold
open ContinuousLinearMap (lsmul)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (partialDeriv)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl.ControlProblem (strain)

variable {d : ℕ} {P : Model d}

private lemma choose_barriers (hP : P.Hypotheses) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) (C : ℝ) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ a ∧ l ≤ u ∧ b ≤ u ∧ u < 1 ∧
      (∀ r ∈ Ioc 0 l, P.beta r < -C) ∧ (∀ r ∈ Ico u 1, C < P.beta r) := by
  have hZero : ∀ᶠ r in 𝓝[>] (0 : ℝ), P.beta r < -C :=
    hP.beta_tendsto_zero.eventually (eventually_lt_atBot _)
  have hOne : ∀ᶠ r in 𝓝[<] (1 : ℝ), C < P.beta r :=
    hP.beta_tendsto_one.eventually (eventually_gt_atTop _)
  obtain ⟨ε, hε, hεprop⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hZero)
  obtain ⟨δ, hδ, hδprop⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hOne)
  let l : ℝ := min a (min (ε / 2) (1 / 2))
  let u : ℝ := max b (max (1 - δ / 2) (1 / 2))
  have hl : l ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hu : 1 / 2 ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨l, u, lt_min ha (lt_min (by positivity) (by norm_num)), min_le_left _ _,
    hl.trans hu, le_max_left _ _, max_lt hb (max_lt (by linarith) (by norm_num)), ?_, ?_⟩
  · intro r hr
    have hrε := hr.2.trans ((min_le_right a _).trans (min_le_left (ε / 2) (1 / 2)))
    apply hεprop (y := r) _ hr.1
    rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
    linarith
  · intro r hr
    have hrδ := ((le_max_left (1 - δ / 2) (1 / 2)).trans (le_max_right b _)).trans hr.1
    apply hδprop (y := r) _ hr.2
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
    linarith

private lemma perturb_bound (hP : P.Hypotheses) :
    ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, |P.perturb r| ≤ C := by
  obtain ⟨K, hK⟩ := hP.perturb_lipschitz
  refine ⟨|P.perturb 0| + K, fun r hr => ?_⟩
  have h := hK.norm_sub_le r 0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hr.1] at h
  have hKr : (K : ℝ) * r ≤ K := mul_le_of_le_one_right K.coe_nonneg hr.2.le
  calc
    |P.perturb r| = |(P.perturb r - P.perturb 0) + P.perturb 0| := by ring_nf
    _ ≤ |P.perturb r - P.perturb 0| + |P.perturb 0| := abs_add_le _ _
    _ ≤ _ := by linarith


private lemma cylinder_measure (D : C2Domain d) (T : ℝ) :
    volume.restrict (cylinder T D.carrier) =
      (volume.restrict (Ioo 0 T)).prod (volume.restrict D.carrier) := by
  rw [cylinder, Measure.volume_eq_prod, Measure.prod_restrict]

private lemma cylinder_finite (D : C2Domain d) (T : ℝ) :
    IsFiniteMeasure (volume.restrict (cylinder T D.carrier)) :=
  ⟨by
    rw [Measure.restrict_apply_univ, cylinder, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) D.isBounded.measure_lt_top⟩

private lemma domain_open (D : C2Domain d) : IsOpen D.carrier := by
  rw [D.carrier_eq]
  exact isOpen_lt D.contDiff_ρ.continuous continuous_const


private lemma inward_balls (D : C2Domain d) (b : E d) (hb : b ∈ closure D.carrier) :
    ∃ r > 0, ∃ v : E d, ∃ c > 0, ∃ δ > 0,
      ∀ x ∈ D.carrier ∩ Metric.ball b r, ∀ ε ∈ Ioo (0 : ℝ) δ,
        Metric.closedBall (x + ε • v) (ε * c) ⊆ D.carrier := by
  have hOpen := domain_open D
  by_cases hbD : b ∈ D.carrier
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hOpen b hbD
    refine ⟨r / 2, half_pos hr, 0, 1, one_pos, r / 2, half_pos hr, ?_⟩
    intro x hx ε hε y hy
    apply hball
    apply Metric.mem_ball.mpr
    simp only [smul_zero, add_zero, mul_one, Metric.mem_closedBall] at hy
    exact (dist_triangle y x b).trans_lt (by linarith [Metric.mem_ball.mp hx.2, hε.2])
  have hρnonpos : D.ρ b ≤ 0 := by
    apply closure_minimal (t := {x | D.ρ x ≤ 0}) _ (isClosed_le D.contDiff_ρ.continuous
      continuous_const) hb
    rw [D.carrier_eq]
    intro x hx
    change D.ρ x ≤ 0
    exact (show D.ρ x < 0 from hx).le
  have hρzero : D.ρ b = 0 := by
    apply le_antisymm hρnonpos
    by_contra! hneg
    apply hbD
    rw [D.carrier_eq]
    exact hneg
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.mp (D.fderiv_ne_zero b hρzero)
  have ha' : fderiv ℝ D.ρ b a ≠ 0 := by simpa using ha
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ D.ρ b v < 0 := by
    rcases lt_or_gt_of_ne ha' with h | h
    · exact ⟨a, h⟩
    · exact ⟨-a, by simpa using neg_neg_of_pos h⟩
  let S : Set (E d × E d) := {z | fderiv ℝ D.ρ z.1 z.2 < 0}
  have hS : IsOpen S :=
    isOpen_lt ((D.contDiff_ρ.continuous_fderiv (by norm_num)).comp continuous_fst
      |>.clm_apply continuous_snd) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS (b, v) hv
  let c := r / 2
  let M := ‖v‖ + c
  have hc : 0 < c := half_pos hr
  have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg v) hc
  refine ⟨c, hc, v, c, hc, c / M, div_pos hc hM, ?_⟩
  intro x hx ε hε y hy
  let w : E d := ε⁻¹ • (y - x)
  have hyx : y = x + ε • w := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hε.1), one_smul, add_sub_cancel]
  have hw : ‖w - v‖ ≤ c := by
    have he : y - (x + ε • v) = ε • (w - v) := by rw [hyx, smul_sub]; abel
    rw [Metric.mem_closedBall, dist_eq_norm, he, norm_smul, Real.norm_of_nonneg hε.1.le] at hy
    exact (mul_le_mul_iff_right₀ hε.1).mp hy
  have hwM : ‖w‖ ≤ M := by
    calc
      ‖w‖ = ‖v + (w - v)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right hw _)
  have hanti : StrictAntiOn (fun t : ℝ => D.ρ (x + t • w)) (Icc 0 ε) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (D.contDiff_ρ.continuous.comp (by fun_prop)).continuousOn
    intro t ht
    have ht' : t ∈ Icc 0 ε := interior_subset ht
    have hxt : dist (x + t • w) b < r := by
      apply (dist_triangle _ x b).trans_lt
      rw [dist_eq_norm (x + t • w) x, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht'.1]
      have hmul := mul_le_mul ht'.2 hwM (norm_nonneg w) hε.1.le
      have hsmall := (lt_div_iff₀ hM).mp hε.2
      linarith [Metric.mem_ball.mp hx.2, show c = r / 2 from rfl]
    have hmem : (x + t • w, w) ∈ Metric.ball (b, v) r := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm w v]
      exact ⟨hxt, hw.trans_lt (half_lt_self hr)⟩
    have hρ := hball hmem
    have htderiv : HasDerivAt (fun s : ℝ => x + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x
    have hde : HasDerivAt (fun s : ℝ => D.ρ (x + s • w)) (fderiv ℝ D.ρ (x + t • w) w) t :=
      (D.contDiff_ρ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t htderiv
    change deriv (fun s : ℝ => D.ρ (x + s • w)) t < 0
    rwa [hde.deriv]
  have hxy := hanti (show (0 : ℝ) ∈ Icc 0 ε from ⟨le_rfl, hε.1.le⟩)
    (show ε ∈ Icc 0 ε from ⟨hε.1.le, le_rfl⟩) hε.1
  change D.ρ (x + ε • w) < D.ρ (x + (0 : ℝ) • w) at hxy
  rw [← hyx, zero_smul, add_zero] at hxy
  rw [D.carrier_eq] at hx ⊢
  exact hxy.trans hx.1


private lemma tendsto_L2_of_dominated {μ : Measure (E d)} {f : ℕ → E d → ℝ}
    (hf : ∀ k, MemLp (f k) 2 μ) {B : E d → ℝ} (hB : MemLp B 2 μ)
    (hbound : ∀ k, ∀ᵐ x ∂μ, ‖f k x‖ ≤ ‖B x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (f k) 2 μ) atTop (𝓝 0) := by
  have hBint := (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mp hB
  have hInt : Tendsto (fun k => ∫ x, ‖f k x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun k x => ‖f k x‖ ^ 2) (f := fun _ => 0) (fun x => ‖B x‖ ^ 2)
      (fun k => (hf k).aestronglyMeasurable.norm.pow 2) hBint
      (fun k => (hbound k).mono fun x hx => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
      (hlim.mono fun x hx => by simpa using hx.norm.pow 2)
    simpa using ht
  have he (k : ℕ) : eLpNorm (f k) 2 μ = ENNReal.ofReal ((∫ x, ‖f k x‖ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹) := by
    rw [(hf k).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp
  simp_rw [he]
  have hc : Continuous (fun r : ℝ => ENNReal.ofReal (r ^ (2 : ℝ)⁻¹)) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const (by positivity))
  simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0),
    ENNReal.ofReal_zero] using (hc.tendsto 0).comp hInt

private noncomputable def mollify (B : ContDiffBump (0 : E d)) (f : E d → ℝ) : E d → ℝ :=
  B.normed volume ⋆[lsmul ℝ ℝ] f

private lemma mollify_smooth (B : ContDiffBump (0 : E d)) {f : E d → ℝ} (hf : MemLp f 2) :
    ContDiff ℝ ∞ (mollify B f) :=
  B.hasCompactSupport_normed.contDiff_convolution_left _ B.contDiff_normed
    (hf.locallyIntegrable (by norm_num))

private lemma mollify_bound (B : ContDiffBump (0 : E d)) {f : E d → ℝ} (hf : MemLp f 2) :
    eLpNorm (mollify B f) 2 volume ≤ eLpNorm f 2 volume := by
  have hk := B.contDiff_normed (μ := volume) (n := (1 : ℕ∞))
  have hKint := hk.continuous.integrable_of_hasCompactSupport B.hasCompactSupport_normed
    (μ := (volume : Measure (E d)))
  have hnorm : eLpNorm (B.normed volume) 1 volume = 1 := by
    rw [(memLp_one_iff_integrable.mpr hKint).eLpNorm_eq_integral_rpow_norm
      one_ne_zero ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, Real.rpow_one, inv_one]
    simp_rw [Real.norm_of_nonneg (B.nonneg_normed _)]
    rw [B.integral_normed, ENNReal.ofReal_one]
  have h := YoungConvolution.eLpNorm_convolution_le hk.continuous.aestronglyMeasurable
    hf.aestronglyMeasurable (p := 1) (q := 2) (r := 2) (by norm_num) (by norm_num) (by norm_num)
    (by ring)
  simpa [mollify, hnorm] using h

private lemma mollify_shift_tendsto {U : Set (E d)} (hU : volume U < ⊤)
    {B : ℕ → ContDiffBump (0 : E d)} (hB : Tendsto (fun k => (B k).rOut) atTop (𝓝 0))
    {v : ℕ → E d} (hv : Tendsto v atTop (𝓝 0))
    {f : E d → ℝ} (hf : MemLp f 2) :
    Tendsto (fun k => eLpNorm ((fun x => mollify (B k) f (x + v k)) - f) 2
      (volume.restrict U)) atTop (𝓝 0) := by
  let μ := volume.restrict U
  have hμ : IsFiniteMeasure μ := ⟨by simpa [μ] using hU⟩
  let M (k : ℕ) (g : E d → ℝ) (x : E d) := mollify (B k) g (x + v k)
  have hMs {g : E d → ℝ} (hg : MemLp g 2) (k : ℕ) : ContDiff ℝ ∞ (M k g) :=
    (mollify_smooth (B k) hg).comp (contDiff_id.add contDiff_const)
  have hcontract {g : E d → ℝ} (hg : MemLp g 2) (k : ℕ) :
      eLpNorm (M k g) 2 μ ≤ eLpNorm g 2 volume := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    change eLpNorm (mollify (B k) g ∘ (· + v k)) 2 volume ≤ _
    rw [eLpNorm_comp_measurePreserving (mollify_smooth (B k) hg).continuous.aestronglyMeasurable
      (measurePreserving_add_right volume (v k))]
    exact mollify_bound (B k) hg
  have hsub {g : E d → ℝ} (hg : MemLp g 2) (k : ℕ) :
      M k f - M k g = M k (f - g) := by
    let K := (B k).normed (volume : Measure (E d))
    have hK := (B k).contDiff_normed (μ := volume) (n := (1 : ℕ∞))
    have hconv {q : E d → ℝ} (hq : MemLp q 2) : ConvolutionExists K q (lsmul ℝ ℝ) volume :=
      (B k).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) hK.continuous
        (hq.locallyIntegrable (by norm_num))
    have h := (hconv (hf.sub hg)).distrib_add (hconv hg)
    rw [sub_add_cancel] at h
    funext x
    have hx := congrFun h (x + v k)
    change mollify (B k) f (x + v k) =
      mollify (B k) (f - g) (x + v k) + mollify (B k) g (x + v k) at hx
    simpa only [M, Pi.sub_apply] using sub_eq_of_eq_add hx
  apply ENNReal.tendsto_nhds_zero.mpr
  intro a ha
  let δ := (min a 1).toReal / 4
  have hmin : min a 1 ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  have hδ : 0 < δ := div_pos (ENNReal.toReal_pos (lt_min ha zero_lt_one).ne' hmin) (by norm_num)
  obtain ⟨g, hgc, hgs, hfg⟩ := hf.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hδ
  have hg : MemLp g 2 := hgs.continuous.memLp_of_hasCompactSupport hgc
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hgs.continuous
  have hC₀ : 0 ≤ C := (norm_nonneg (g 0)).trans (hC 0)
  have hclose (k : ℕ) (x : E d) : ‖M k g x - g x‖ ≤ 2 * C := by
    have hdist := dist_convolution_le (μ := volume) (g := g) (x₀ := x + v k) (z₀ := g x)
      (by positivity : 0 ≤ 2 * C) (by rw [(B k).support_normed_eq])
      (B k).nonneg_normed (B k).integral_normed hgs.continuous.aestronglyMeasurable
      (fun y _ => (dist_le_norm_add_norm _ _).trans (by linarith [hC y, hC x]))
    simpa [M, mollify, dist_eq_norm] using hdist
  have ht : Tendsto (fun k => eLpNorm (M k g - g) 2 μ) atTop (𝓝 0) := by
    refine tendsto_L2_of_dominated
      (fun k => (memLp_top_of_bound ((hMs hg k).continuous.aestronglyMeasurable.sub
        hgs.continuous.aestronglyMeasurable) (2 * C) (ae_of_all _ (hclose k))).mono_exponent le_top)
      (memLp_const (2 * C)) (fun k => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2 * C)]
        exact hclose k x) ?_
    apply ae_of_all
    intro x
    have hx := ContDiffBump.convolution_tendsto_right (μ := volume) (g := fun _ => g) hB
      (Eventually.of_forall fun _ => hgs.continuous.aestronglyMeasurable)
      ((hgs.continuous.tendsto x).comp tendsto_snd)
      (by simpa using tendsto_const_nhds.add hv)
    have hconst : Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x)) := tendsto_const_nhds
    simpa only [M, mollify, sub_self, Pi.sub_apply] using hx.sub hconst
  filter_upwards [ht.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ))] with k hk
  change eLpNorm (M k f - f) 2 μ ≤ a
  have he : M k f - f = (M k f - M k g) + (M k g - g) + (g - f) := by abel
  rw [he]
  calc
    _ ≤ eLpNorm (M k f - M k g) 2 μ + eLpNorm (M k g - g) 2 μ + eLpNorm (g - f) 2 μ := by
      grw [eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2),
        eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)]
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ := by
      rw [hsub hg, eLpNorm_sub_comm (f := g) (g := f)]
      exact add_le_add (add_le_add ((hcontract (hf.sub hg) k).trans hfg) hk.le)
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hfg)
    _ ≤ a := by
      have hδsum : δ + δ + δ ≤ (min a 1).toReal := by
        dsimp only [δ]
        linarith [ENNReal.toReal_nonneg (a := min a 1)]
      rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (add_nonneg hδ.le hδ.le) hδ.le]
      exact (ENNReal.ofReal_le_ofReal hδsum).trans
        ((ENNReal.ofReal_toReal hmin).le.trans (min_le_left _ _))


private lemma mollify_partial {U : Set (E d)} (hU : MeasurableSet U) {f g : E d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) {i : Fin d}
    (hd : IsWeakPartialDerivOn U i f g) (B : ContDiffBump (0 : E d))
    {x : E d} (hx : Metric.closedBall x B.rOut ⊆ U) :
    partialDeriv i (mollify B (U.indicator f)) x = mollify B (U.indicator g) x := by
  let K := B.normed (volume : Measure (E d))
  let e := EuclideanSpace.single i (1 : ℝ)
  let η (y : E d) := K (x - y)
  have hK : ContDiff ℝ ∞ K := B.contDiff_normed
  have hKc : HasCompactSupport K := B.hasCompactSupport_normed
  have hη : IsTestFunctionOn U η := by
    refine ⟨hK.comp (contDiff_const.sub contDiff_id),
      hKc.comp_homeomorph (Homeomorph.subLeft x),
      (closure_minimal ?_ Metric.isClosed_closedBall).trans hx⟩
    intro y hy
    have hy' : x - y ∈ Function.support K := hy
    rw [B.support_normed_eq] at hy'
    rw [Metric.mem_closedBall, dist_eq_norm_sub']
    exact (mem_ball_zero_iff.mp hy').le
  have hdη (y : E d) : partialDeriv i η y = -fderiv ℝ K (x - y) e := by
    have hs : HasFDerivAt (fun z : E d => x - z) (0 - ContinuousLinearMap.id ℝ (E d)) y :=
      (hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)
    have hcomp := (hK.differentiable (by simp) _).hasFDerivAt.comp y hs
    change fderiv ℝ (K ∘ (x - ·)) y e = _
    rw [hcomp.fderiv]
    simp
  have hleft : LocallyIntegrable (U.indicator f) volume :=
    ((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr hf).locallyIntegrable (by norm_num)
  have hind (q a : E d → ℝ) : (∫ y, U.indicator q y * a y) = ∫ y in U, q y * a y := by
    rw [← integral_indicator hU]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by by_cases hy : y ∈ U <;> simp [hy]
  have hcomm : mollify B (U.indicator f) = U.indicator f ⋆[lsmul ℝ ℝ] K := by
    funext y
    change (K ⋆[lsmul ℝ ℝ] U.indicator f) y = _
    rw [convolution_lsmul_swap (f := K), convolution_lsmul (f := U.indicator f)]
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  rw [partialDeriv, hcomm, (hKc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hleft
      (hK.of_le (by simp)) x).fderiv,
    convolution_precompR_apply _ hleft (hKc.fderiv ℝ) (hK.continuous_fderiv (by simp))]
  change (∫ y, U.indicator f y * fderiv ℝ K (x - y) e) = _
  have he := hd η hη
  simp only [hdη, mul_neg, integral_neg, neg_inj] at he
  rw [hind, he, ← hind, mollify, convolution_lsmul_swap]
  apply integral_congr_ae
  exact ae_of_all _ fun y => mul_comm _ _

private lemma L2_mul_tendsto {μ : Measure (E d)} {a : ℕ → E d → ℝ} {b : ℕ → E d → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ k, AEStronglyMeasurable (a k) μ)
    (hb : ∀ k, AEStronglyMeasurable (b k) μ) (hbound : ∀ k x, ‖a k x‖ ≤ C)
    (hlim : Tendsto (fun k => eLpNorm (b k) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (a k * b k) 2 μ) atTop (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.ofReal_ne_top (r := C)))
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) ?_
  intro k
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 ((ha k).mul (hb k))
  exact ae_of_all _ fun x => by
    rw [← ofReal_norm, ← ofReal_norm, Pi.mul_apply, norm_mul, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hbound k x) (norm_nonneg _))

private lemma L2_sum_tendsto {ι : Type*} [Fintype ι] {μ : Measure (E d)}
    {f : ι → ℕ → E d → ℝ}
    (h : ∀ i, Tendsto (fun k => eLpNorm (f i k) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (∑ i, f i k) 2 μ) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ (fun i _ => h i)
  simp only [Finset.sum_const_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun _ => eLpNorm_sum_le (by norm_num)

private lemma smooth_spatial_approximation (D : C2Domain d) {f : E d → ℝ}
    {g : Fin d → E d → ℝ} (hf : MemLp f 2 (volume.restrict D.carrier))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict D.carrier))
    (hd : ∀ i, IsWeakPartialDerivOn D.carrier i f (g i)) :
    ∃ η : ℕ → E d → ℝ, (∀ k, IsTestFunctionOn univ (η k)) ∧
      Tendsto (fun k => eLpNorm (η k - f) 2 (volume.restrict D.carrier)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (η k) - g i) 2
        (volume.restrict D.carrier)) atTop (𝓝 0) := by
  classical
  let U := D.carrier
  let μ := volume.restrict U
  let α := closure U
  have hU := domain_open D
  choose r hr v c hc δ hδ hin using fun b : α => inward_balls D b b.property
  let P (b : α) : Set (E d) := Metric.ball b (r b)
  have hcov : closure U ⊆ ⋃ b, P b := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨J, hJ⟩ := D.isBounded.isCompact_closure.elim_finite_subcover P
    (fun _ => Metric.isOpen_ball) hcov
  let ι := ↥J
  have hcover : closure U ⊆ ⋃ j : ι, P j.1 := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hJ hx)
    obtain ⟨hjJ, hjP⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j, hjJ⟩, hjP⟩
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E d)
    isClosed_closure (fun j : ι => P j.1) (fun _ => Metric.isOpen_ball) hcover
  have hψs (j : ι) : ContDiff ℝ ∞ (ψ j) := (ψ j).contMDiff.contDiff
  have hψc (j : ι) : HasCompactSupport (ψ j) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      ((hψ j).trans Metric.ball_subset_closedBall)
  have hψsum {x : E d} (hx : x ∈ U) : ∑ j : ι, ψ j x = 1 :=
    ψ.sum_finsupport' x (subset_closure hx) (Finset.subset_univ _)
  have happ (j : ι) : ∃ ε : ℕ → ℝ, (∀ k, ε k ∈ Ioo 0 (δ j)) ∧ Tendsto ε atTop (𝓝 0) := by
    obtain ⟨ε, _, he, hlim⟩ := exists_seq_strictAnti_tendsto' (hδ j)
    exact ⟨ε, he, hlim⟩
  choose ε hε hεt using happ
  let B (j : ι) (k : ℕ) : ContDiffBump (0 : E d) :=
    ⟨ε j k * c j / 2, ε j k * c j, half_pos (mul_pos (hε j k).1 (hc j)),
      half_lt_self (mul_pos (hε j k).1 (hc j))⟩
  let M (q : E d → ℝ) (j : ι) (k : ℕ) (x : E d) :=
    mollify (B j k) (U.indicator q) (x + ε j k • v j)
  have hm {q : E d → ℝ} (hq : MemLp q 2 μ) : MemLp (U.indicator q) 2 :=
    (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hq
  have hM {q : E d → ℝ} (hq : MemLp q 2 μ) (j : ι) (k : ℕ) : ContDiff ℝ ∞ (M q j k) :=
    (mollify_smooth _ (hm hq)).comp (contDiff_id.add contDiff_const)
  have hlim {q : E d → ℝ} (hq : MemLp q 2 μ) (j : ι) :
      Tendsto (fun k => eLpNorm (M q j k - q) 2 μ) atTop (𝓝 0) := by
    have he := mollify_shift_tendsto D.isBounded.measure_lt_top
      (B := B j) (by simpa [B] using (hεt j).mul_const (c j))
      (v := fun k => ε j k • v j) (by simpa using (hεt j).smul_const (v j)) (hm hq)
    apply he.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    simp [M, U, hx]
  let η (k : ℕ) (x : E d) := ∑ j : ι, ψ j x * M f j k x
  have hs (k : ℕ) : IsTestFunctionOn univ (η k) := by
    have hc (S : Finset ι) : HasCompactSupport (fun x => ∑ j ∈ S, ψ j x * M f j k x) := by
      classical
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change HasCompactSupport (0 : E d → ℝ)
        exact HasCompactSupport.zero
      | insert j S hj ih =>
        simp only [Finset.sum_insert hj]
        change HasCompactSupport
          ((ψ j : E d → ℝ) * M f j k + (fun x => ∑ i ∈ S, ψ i x * M f i k x))
        exact ((hψc j).mul_right (f' := M f j k)).add ih
    exact ⟨ContDiff.sum (fun j _ => (hψs j).mul (hM hf j k)), hc Finset.univ, subset_univ _⟩
  have hcomb {q : E d → ℝ} (hq : MemLp q 2 μ) (p : ι → E d → ℝ)
      (hp : ∀ j, HasCompactSupport (p j)) (hpc : ∀ j, Continuous (p j)) :
      Tendsto (fun k => eLpNorm (∑ j, p j * (M q j k - q)) 2 μ) atTop (𝓝 0) := by
    apply L2_sum_tendsto
    intro j
    obtain ⟨C, hC⟩ := (hp j).exists_bound_of_continuous (hpc j)
    exact L2_mul_tendsto ((norm_nonneg (p j 0)).trans (hC 0))
      (fun _ => (hpc j).aestronglyMeasurable)
      (fun k => (hM hq j k).continuous.aestronglyMeasurable.sub hq.aestronglyMeasurable)
      (fun _ => hC) (hlim hq j)
  refine ⟨η, hs, ?_, fun i => ?_⟩
  · apply (hcomb hf (fun j => ψ j) hψc (fun j => (hψs j).continuous)).congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hψsum hx, one_mul, η]
  · let p (j : ι) := partialDeriv i (ψ j)
    have hpc (j : ι) : HasCompactSupport (p j) := (hψc j).fderiv_apply (𝕜 := ℝ) _
    have hpcont (j : ι) : Continuous (p j) :=
      ((hψs j).continuous_fderiv (by simp)).clm_apply continuous_const
    have hfirst := hcomb hf p hpc hpcont
    have hsecond := hcomb (hg i) (fun j => ψ j) hψc (fun j => (hψs j).continuous)
    have ht := hfirst.add hsecond
    rw [add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      (fun k => ?_)
    refine le_trans ?_ (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    apply le_of_eq
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    have hsum : (∑ j, p j x) = 0 := by
      have he : (fun y => ∑ j : ι, ψ j y) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [hU.mem_nhds hx] with y hy using hψsum hy
      have hd := congrArg (fun L : E d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) he.fderiv_eq
      simpa [p, partialDeriv, fderiv_fun_sum (fun j _ => (hψs j).differentiable (by simp) x)]
        using hd
    have hgrad (j : ι) : ψ j x * partialDeriv i (M f j k) x = ψ j x * M (g i) j k x := by
      by_cases hxs : x ∈ tsupport (ψ j)
      · have hdx := mollify_partial hU.measurableSet hf (hd i) (B j k)
          (hin j x ⟨hx, hψ j hxs⟩ (ε j k) (hε j k))
        have hshift : HasFDerivAt (fun y : E d => y + ε j k • v j)
            (ContinuousLinearMap.id ℝ (E d)) x := (hasFDerivAt_id x).add_const _
        have he := ((mollify_smooth (B j k) (hm hf)).differentiable (by simp)
          (x + ε j k • v j)).hasFDerivAt.comp x hshift
        have hde : partialDeriv i (M f j k) x = M (g i) j k x := by
          change fderiv ℝ (mollify (B j k) (U.indicator f) ∘ (· + ε j k • v j)) x
            (EuclideanSpace.single i 1) = _
          rw [he.fderiv]
          rw [ContinuousLinearMap.comp_id]
          change partialDeriv i (mollify (B j k) (U.indicator f)) (x + ε j k • v j) = _
          exact hdx
        rw [hde]
      · simp [image_eq_zero_of_notMem_tsupport hxs]
    have hηd : partialDeriv i (η k) x =
        ∑ j : ι, (p j x * M f j k x + ψ j x * M (g i) j k x) := by
      unfold η partialDeriv
      rw [fderiv_fun_sum (fun j _ => ((hψs j).mul (hM hf j k)).differentiable (by simp) x)]
      simp only [_root_.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [fderiv_fun_mul ((hψs j).differentiable (by simp) x)
        ((hM hf j k).differentiable (by simp) x)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      change ψ j x * partialDeriv i (M f j k) x + M f j k x * p j x = _
      rw [hgrad, add_comm, mul_comm (M f j k x)]
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, hηd,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, hψsum hx, zero_mul, one_mul, sub_zero,
      Finset.sum_add_distrib, add_sub_assoc]

private lemma source_bound (hP : P.Hypotheses) :
    ∃ C : ℝ, ∀ᵐ y : ℝ × E d ∂volume.restrict (cylinder P.T P.dom.carrier),
        ∀ r ∈ Ioo (0 : ℝ) 1, ∀ a e, |P.perturb r - P.ι y.1 y.2 + P.Ψ (y.2, a, e)| ≤ C := by
  obtain ⟨Cπ, hπ⟩ := perturb_bound hP
  obtain ⟨CΨ, hΨ⟩ := hP.Ψ_bounded
  let Cι := (eLpNormEssSup (Function.uncurry P.ι)
    (volume.restrict (cylinder P.T P.dom.carrier))).toReal
  have hι_fin : eLpNormEssSup (Function.uncurry P.ι)
      (volume.restrict (cylinder P.T P.dom.carrier)) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hP.ι_memLp_top.aestronglyMeasurable]
    exact hP.ι_memLp_top.eLpNorm_lt_top.ne
  have hι : ∀ᵐ y : ℝ × E d ∂volume.restrict (cylinder P.T P.dom.carrier), |P.ι y.1 y.2| ≤ Cι := by
    filter_upwards [ae_le_eLpNormEssSup (f := Function.uncurry P.ι)
      (μ := volume.restrict (cylinder P.T P.dom.carrier))] with y hy
    simpa [Cι, Real.norm_eq_abs, Function.uncurry] using ENNReal.toReal_mono hι_fin hy
  have hΩ := domain_open P.dom
  refine ⟨Cπ + Cι + CΨ, ?_⟩
  filter_upwards [hι, ae_restrict_mem (measurableSet_Ioo.prod hΩ.measurableSet :
      MeasurableSet (cylinder P.T P.dom.carrier))] with y hi hy
  intro r hr a e
  have hψ := hΨ (y.2, a, e) ⟨hy.2, mem_univ _⟩
  calc
    |P.perturb r - P.ι y.1 y.2 + P.Ψ (y.2, a, e)| ≤
        |P.perturb r - P.ι y.1 y.2| + |P.Ψ (y.2, a, e)| := abs_add_le _ _
    _ ≤ (|P.perturb r| + |P.ι y.1 y.2|) + |P.Ψ (y.2, a, e)| :=
      add_le_add_left (abs_sub _ _) _
    _ ≤ _ := add_le_add (add_le_add (hπ r hr) hi) hψ

private lemma primitive_chain {g F G : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T) {K : ℝ≥0}
    (hF : LipschitzWith K F) (hderiv : ∀ r, HasDerivAt F (G r) r) :
    (∫ t in Ioo 0 T, g t * G (c + ∫ u in (0 : ℝ)..t, g u)) =
      F (c + ∫ u in (0 : ℝ)..T, g u) - F c := by
  let v (t : ℝ) := c + ∫ u in (0 : ℝ)..t, g u
  have hv : AbsolutelyContinuousOnInterval v 0 T := by
    have hc : LipschitzWith 1 (fun r : ℝ => c + r) := (isometry_add_left c).lipschitzWith
    exact hc.comp_absolutelyContinuousOnInterval
      (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hAC : AbsolutelyContinuousOnInterval (F ∘ v) 0 T :=
    hF.comp_absolutelyContinuousOnInterval hv
  have hFTC := hAC.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo] at hFTC
  simp only [Function.comp_apply, v, intervalIntegral.integral_same, add_zero] at hFTC
  convert hFTC using 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) T)),
    ae_restrict_of_ae hg.ae_hasDerivAt_integral] with t ht hd
  have htu : t ∈ uIcc 0 T := by
    rw [uIcc_of_le hT]
    exact ⟨ht.1.le, ht.2.le⟩
  have hzero : (0 : ℝ) ∈ uIcc 0 T := left_mem_uIcc
  have hvd : HasDerivAt v (g t) t := (hd htu 0 hzero).const_add c
  rw [((hderiv (v t)).comp t hvd).deriv, mul_comm]


private lemma time_energy (D : C2Domain d) {T : ℝ} (hT : 0 < T)
    {z₀ : E d → ℝ} {z g : ℝ → E d → ℝ}
    (htime : D.IsTimePrimitive T z₀ g z)
    (hz₀ : AEStronglyMeasurable z₀ (volume.restrict D.carrier))
    (hz : AEStronglyMeasurable (Function.uncurry z) (volume.restrict (cylinder T D.carrier)))
    {H W : ℝ → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H)
    (hHW : ∀ r, HasDerivAt H (W r) r)
    (hW : Continuous W) (hWbound : ∀ r, ‖W r‖ ≤ 1) (hHpos : ∀ r, 0 ≤ H r)
    (hinit : ∀ᵐ x ∂volume.restrict D.carrier, H (z₀ x) = 0) :
    0 ≤ ∫ y in cylinder T D.carrier, g y.1 y.2 * W (z y.1 y.2) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let ν : Measure (E d) := volume.restrict D.carrier
  have hμ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hν : IsFiniteMeasure ν :=
    ⟨by simpa [ν] using D.isBounded.measure_lt_top (μ := volume)⟩
  have hg : MemLp (Function.uncurry g) 2 (μ.prod ν) := by
    simpa only [cylinder_measure] using htime.1
  have hzm : AEStronglyMeasurable (Function.uncurry z) (μ.prod ν) := by
    simpa only [cylinder_measure] using hz
  let gm := hg.aestronglyMeasurable.mk (Function.uncurry g)
  let zm := hzm.mk (Function.uncurry z)
  let z₀m := hz₀.mk z₀
  have hgm := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hzm' := hzm.stronglyMeasurable_mk
  have hz₀m := hz₀.stronglyMeasurable_mk
  have hg_ae := hg.aestronglyMeasurable.ae_eq_mk
  have hg_swap := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hg_ae
  have hg_slice : ∀ᵐ x ∂ν, (fun t => g t x) =ᵐ[μ] fun t => gm (t, x) :=
    Measure.ae_ae_of_ae_prod hg_swap
  have hz_slice := Measure.ae_ae_of_ae_prod hzm.ae_eq_mk
  let v (y : ℝ × E d) := z₀m y.2 + ∫ u in Ioc 0 y.1, gm (u, y.2)
  have hv : Measurable v := by
    apply (hz₀m.measurable.comp measurable_snd).add
    have hh : Measurable (fun q : (ℝ × E d) × ℝ =>
        (Ioc 0 q.1.1).indicator (fun t => gm (t, q.1.2)) q.2) := by
      change Measurable (({q : (ℝ × E d) × ℝ | 0 < q.2 ∧ q.2 ≤ q.1.1}).indicator
        (fun q => gm (q.2, q.1.2)))
      exact (hgm.measurable.comp (by fun_prop)).indicator
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)))
    simpa only [v, ← integral_indicator measurableSet_Ioc] using
      hh.stronglyMeasurable.integral_prod_right'.measurable
  have hvol : ∀ᵐ x ∂ν, ∀ t ∈ Icc 0 T, (∫ u in Ioc 0 t, g u x) =
      ∫ u in Ioc 0 t, gm (u, x) := by
    filter_upwards [hg_slice] with x hx t ht
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hsub : Ioo 0 t ⊆ Ioo 0 T := fun _ hu => ⟨hu.1, hu.2.trans_le ht.2⟩
    exact integral_congr_ae (ae_mono (Measure.restrict_mono hsub le_rfl) hx)
  have hzv : zm =ᵐ[μ.prod ν] v := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hzm'.measurable hv)).2
    filter_upwards [hz_slice, ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo 0 T))]
      with t ht htI
    filter_upwards [ht, hvol, hz₀.ae_eq_mk, htime.2 t ⟨htI.1.le, htI.2.le⟩] with x hx hi h0 htx
    exact hx.symm.trans (htx.trans (congrArg₂ (· + ·) h0 (hi t ⟨htI.1.le, htI.2.le⟩)))
  have hzg : (fun y : ℝ × E d => g y.1 y.2 * W (z y.1 y.2)) =ᵐ[μ.prod ν]
      fun y => gm y * W (v y) :=
    hg_ae.mul (hzm.ae_eq_mk.trans hzv |>.fun_comp W)
  have hWmem : MemLp (fun y : ℝ × E d => W (z y.1 y.2)) ∞ (μ.prod ν) :=
    memLp_top_of_bound (hW.comp_aestronglyMeasurable hzm) 1 (ae_of_all _ fun _ => hWbound _)
  have hprod : Integrable (fun y : ℝ × E d => g y.1 y.2 * W (z y.1 y.2)) (μ.prod ν) :=
    hg.integrable (by norm_num) |>.mul_of_top_left hWmem
  have hprod' := hprod.congr hzg
  rw [cylinder_measure]
  change 0 ≤ ∫ y : ℝ × E d, g y.1 y.2 * W (z y.1 y.2) ∂(μ.prod ν)
  rw [integral_congr_ae hzg, integral_prod_symm _ hprod']
  apply integral_nonneg_of_ae
  filter_upwards [(hg.integrable (by norm_num) |>.congr hg_ae).prod_left_ae, hz₀.ae_eq_mk, hinit]
    with x hx hx₀ hi
  have hgInt : IntervalIntegrable (fun t => gm (t, x)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hx
  have hvx (t : ℝ) (ht : 0 ≤ t) : v (t, x) =
      z₀m x + ∫ u in (0 : ℝ)..t, gm (u, x) := by
    rw [intervalIntegral.integral_of_le ht]
  have he := primitive_chain hT.le hgInt hH hHW (c := z₀m x)
  have heq : (∫ t, gm (t, x) * W (v (t, x)) ∂μ) =
      H (z₀m x + ∫ u in (0 : ℝ)..T, gm (u, x)) - H (z₀m x) := by
    rw [← he]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo 0 T))] with t ht
    rw [hvx t ht.1.le]
  change z₀ x = z₀m x at hx₀
  rw [heq, ← hx₀, hi, sub_zero]
  exact hHpos _


private noncomputable def transitionPrimitive (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, Real.smoothTransition t

private lemma transitionPrimitive_deriv (r : ℝ) :
    HasDerivAt transitionPrimitive (Real.smoothTransition r) r :=
  intervalIntegral.integral_hasDerivAt_right
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    Real.smoothTransition.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    Real.smoothTransition.continuous.continuousAt

private lemma transitionPrimitive_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    transitionPrimitive r = 0 := by
  rw [transitionPrimitive, intervalIntegral.integral_symm r 0, neg_eq_zero]
  calc
    (∫ t in r..0, Real.smoothTransition t) = ∫ t in r..0, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hr]
      exact fun t ht => Real.smoothTransition.zero_of_nonpos ht.2
    _ = 0 := by simp

private lemma transitionPrimitive_nonneg (r : ℝ) : 0 ≤ transitionPrimitive r := by
  by_cases hr : r ≤ 0
  · rw [transitionPrimitive_of_nonpos hr]
  · exact intervalIntegral.integral_nonneg_of_forall (le_of_not_ge hr) Real.smoothTransition.nonneg

private noncomputable def intervalTest (l u r : ℝ) : ℝ :=
  Real.smoothTransition (r - u) - Real.smoothTransition (l - r)

private lemma intervalTest_bound (l u r : ℝ) : ‖intervalTest l u r‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  unfold intervalTest
  constructor <;> linarith [Real.smoothTransition.nonneg (r - u),
    Real.smoothTransition.nonneg (l - r), Real.smoothTransition.le_one (r - u),
    Real.smoothTransition.le_one (l - r)]

private lemma intervalTest_sign {l u r f : ℝ} (hlu : l ≤ u)
    (hlo : r < l → f < 0) (hhi : u < r → 0 < f) :
    0 ≤ f * intervalTest l u r ∧ (f * intervalTest l u r = 0 → l ≤ r ∧ r ≤ u) := by
  by_cases hl : l ≤ r
  · rw [intervalTest, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hl), sub_zero]
    by_cases hu : r ≤ u
    · simp [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu), hl, hu]
    · have hp := mul_pos (hhi (lt_of_not_ge hu))
        (Real.smoothTransition.pos_of_pos (sub_pos.mpr (lt_of_not_ge hu)))
      exact ⟨hp.le, fun h => (hp.ne' h).elim⟩
  · have hrl := lt_of_not_ge hl
    rw [intervalTest, Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr (hrl.le.trans hlu)), zero_sub]
    have hp := mul_pos_of_neg_of_neg (hlo hrl)
      (neg_neg_of_pos (Real.smoothTransition.pos_of_pos (sub_pos.mpr hrl)))
    exact ⟨hp.le, fun h => (hp.ne' h).elim⟩

private lemma residual_integrable (P : Model d) {χ} {s : State d}
    (hP : P.Hypotheses) (hs : P.IsWeakSolution χ s) {C : ℝ}
    (hC : ∀ᵐ y : ℝ × E d ∂volume.restrict (cylinder P.T P.dom.carrier),
      ∀ r ∈ Ioo (0 : ℝ) 1, ∀ a e, |P.perturb r - P.ι y.1 y.2 + P.Ψ (y.2, a, e)| ≤ C) :
    MemLp (fun y : ℝ × E d => P.perturb (s.z y.1 y.2) - P.ι y.1 y.2 +
      P.Ψ (y.2, s.φ y.1 y.2, strain s.Du y.1 y.2)) 2
      (volume.restrict (cylinder P.T P.dom.carrier)) := by
  classical
  let μ := volume.restrict (cylinder P.T P.dom.carrier)
  have : IsFiniteMeasure μ := cylinder_finite P.dom P.T
  have hd : 0 < d := by rcases hP.dim with hd | hd <;> omega
  let i : Fin d := ⟨0, hd⟩
  have hz := (hs.z_grad i).1.aestronglyMeasurable
  have hφ := (hs.φ_grad i).1.aestronglyMeasurable
  obtain ⟨K, hK⟩ := hP.perturb_lipschitz
  have hp := hK.continuous.comp_aestronglyMeasurable hz
  have hstrain : AEMeasurable (fun y : ℝ × E d => strain s.Du y.1 y.2) μ := by
    refine aemeasurable_pi_iff.mpr fun j => aemeasurable_pi_iff.mpr fun k => ?_
    exact (((hs.u_grad j k).2.1.aestronglyMeasurable.aemeasurable.add
      (hs.u_grad k j).2.1.aestronglyMeasurable.aemeasurable).div_const 2)
  let S := P.dom.carrier ×ˢ (univ : Set (ℝ × (Fin d → Fin d → ℝ)))
  have hS : MeasurableSet S := (domain_open P.dom).measurableSet.prod MeasurableSet.univ
  have hΨm : Measurable (S.piecewise P.Ψ (fun _ => 0)) :=
    hP.Ψ_contDiffOn.continuousOn.measurable_piecewise continuousOn_const hS
  have hsm : AEMeasurable (fun y : ℝ × E d => (y.2, s.φ y.1 y.2, strain s.Du y.1 y.2)) μ :=
    measurable_snd.aemeasurable.prodMk (hφ.aemeasurable.prodMk hstrain)
  have hΨ : AEStronglyMeasurable (fun y : ℝ × E d =>
      P.Ψ (y.2, s.φ y.1 y.2, strain s.Du y.1 y.2)) μ := by
    apply (hΨm.comp_aemeasurable hsm).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (domain_open P.dom).measurableSet :
        MeasurableSet (cylinder P.T P.dom.carrier))] with y hy
    exact piecewise_eq_of_mem S P.Ψ _ ⟨hy.2, mem_univ _⟩
  have hb : MemLp (fun y : ℝ × E d => P.perturb (s.z y.1 y.2) - P.ι y.1 y.2 +
      P.Ψ (y.2, s.φ y.1 y.2, strain s.Du y.1 y.2)) ∞ μ := by
    apply memLp_top_of_bound ((hp.sub hP.ι_memLp_top.aestronglyMeasurable).add hΨ) C
    filter_upwards [hC, hs.z_bounds] with y hy hz
    exact (Real.norm_eq_abs _).trans_le (hy _ hz _ _)
  exact hb.mono_exponent le_top

private lemma separation_of_tested_equation (P : Model d) {χ} {s : State d}
    (hP : P.Hypotheses) (hs : P.IsWeakSolution χ s) {l u : ℝ} (hlu : l ≤ u)
    (hinit : ∀ᵐ x ∂volume.restrict P.dom.carrier, l ≤ P.z₀ x ∧ P.z₀ x ≤ u)
    {F : ℝ × E d → ℝ}
    (hF : MemLp F 2 (volume.restrict (cylinder P.T P.dom.carrier)))
    (hFsign : ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier),
      (s.z y.1 y.2 < l → F y < 0) ∧ (u < s.z y.1 y.2 → 0 < F y))
    (htest : ∀ᵐ t ∂volume.restrict (Ioo 0 P.T),
      (∫ x in P.dom.carrier, (s.zt t x + F (t, x)) * intervalTest l u (s.z t x)) ≤ 0) :
    ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier), l ≤ s.z y.1 y.2 ∧ s.z y.1 y.2 ≤ u := by
  let μ : Measure (ℝ × E d) := volume.restrict (cylinder P.T P.dom.carrier)
  have : IsFiniteMeasure μ := cylinder_finite P.dom P.T
  have hd : 0 < d := by rcases hP.dim with hd | hd <;> omega
  have hz := (hs.z_grad ⟨0, hd⟩).1.aestronglyMeasurable
  let W := intervalTest l u
  have hW : Continuous W :=
    (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)).sub
      (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id))
  let H (r : ℝ) := transitionPrimitive (r - u) + transitionPrimitive (l - r)
  have hHW (r : ℝ) : HasDerivAt H (W r) r := by
    have h₁ := (transitionPrimitive_deriv (r - u)).comp r ((hasDerivAt_id r).sub_const u)
    have h₂ := (transitionPrimitive_deriv (l - r)).comp r
      ((hasDerivAt_const r l).sub (hasDerivAt_id r))
    simpa [H, W, intervalTest, sub_eq_add_neg] using h₁.fun_add h₂
  have hH : LipschitzWith 1 H := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun r => (hHW r).differentiableAt)
    intro r
    rw [(hHW r).deriv]
    exact_mod_cast intervalTest_bound l u r
  have hpos (r : ℝ) : 0 ≤ H r :=
    add_nonneg (transitionPrimitive_nonneg _) (transitionPrimitive_nonneg _)
  have hi : ∀ᵐ x ∂volume.restrict P.dom.carrier, H (P.z₀ x) = 0 := by
    filter_upwards [hinit] with x hx
    dsimp only [H]
    rw [transitionPrimitive_of_nonpos (sub_nonpos.mpr hx.2),
      transitionPrimitive_of_nonpos (sub_nonpos.mpr hx.1), add_zero]
  have htime := time_energy P.dom hP.T_pos hs.z_time hP.z₀_mem.1.aestronglyMeasurable
    hz hH hHW hW (intervalTest_bound l u) hpos hi
  have hmem : MemLp (fun y : ℝ × E d => W (s.z y.1 y.2)) ∞ μ :=
    memLp_top_of_bound (hW.comp_aestronglyMeasurable hz) 1
      (ae_of_all _ fun _ => intervalTest_bound l u _)
  have htInt : Integrable (fun y => s.zt y.1 y.2 * W (s.z y.1 y.2)) μ :=
    (hs.z_time.1.integrable (by norm_num)).mul_of_top_left hmem
  have hFInt : Integrable (fun y => F y * W (s.z y.1 y.2)) μ :=
    (hF.integrable (by norm_num)).mul_of_top_left hmem
  have hInt : Integrable (fun y : ℝ × E d => (s.zt y.1 y.2 + F y) * W (s.z y.1 y.2)) μ := by
    simpa only [Pi.add_apply, add_mul] using htInt.fun_add hFInt
  have hQ : (∫ y, (s.zt y.1 y.2 + F y) * W (s.z y.1 y.2) ∂μ) ≤ 0 := by
    dsimp only [μ] at hInt ⊢
    rw [cylinder_measure] at hInt ⊢
    rw [integral_prod _ hInt]
    exact integral_nonpos_of_ae htest
  simp only [add_mul] at hQ
  rw [integral_add htInt hFInt] at hQ
  have hsign : ∀ᵐ y ∂μ, 0 ≤ F y * W (s.z y.1 y.2) ∧
      (F y * W (s.z y.1 y.2) = 0 → l ≤ s.z y.1 y.2 ∧ s.z y.1 y.2 ≤ u) :=
    hFsign.mono fun y hy => intervalTest_sign hlu hy.1 hy.2
  have hnonneg := hsign.mono fun _ h => h.1
  have hzero : ∫ y, F y * W (s.z y.1 y.2) ∂μ = 0 := by
    change 0 ≤ ∫ y, s.zt y.1 y.2 * W (s.z y.1 y.2) ∂μ at htime
    exact le_antisymm (by linarith) (integral_nonneg_of_ae hnonneg)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnonneg hFInt).mp hzero, hsign] with y hy hsy
  exact hsy.2 hy


private lemma memLp_two_slices (D : C2Domain d) (T : ℝ) {f : ℝ × E d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cylinder T D.carrier))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (fun x => f (t, x)) 2 (volume.restrict D.carrier) := by
  rw [cylinder_measure] at hf
  have hp := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hp.prod_right_ae] with t ht hp'
  exact (memLp_two_iff_integrable_sq ht).mpr hp'

private lemma smooth_test_memLp {U : Set (E d)} {η : E d → ℝ}
    (hη : IsTestFunctionOn univ η) :
    MemLp η 2 (volume.restrict U) ∧ ∀ i, MemLp (partialDeriv i η) 2 (volume.restrict U) := by
  refine ⟨(hη.1.continuous.memLp_of_hasCompactSupport hη.2.1).restrict U, fun i => ?_⟩
  have hcont : Continuous (partialDeriv i η) :=
    (hη.1.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hcont.memLp_of_hasCompactSupport (hη.2.1.fderiv_apply (𝕜 := ℝ) _)).restrict U

private lemma pairing_limit {U : Set (E d)} {f a : E d → ℝ} {b : ℕ → E d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (ha : MemLp a 2 (volume.restrict U))
    (hb : ∀ k, MemLp (b k) 2 (volume.restrict U))
    (hlim : Tendsto (fun k => eLpNorm (b k - a) 2 (volume.restrict U)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in U, f x * b k x) atTop (𝓝 (∫ x in U, f x * a x)) := by
  have hap : Tendsto (fun k => (hb k).toLp (b k)) atTop (𝓝 (ha.toLp a)) := by
    refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with k hk
    simpa only [Lp.edist_toLp_toLp, mem_Iio] using hk
  have hpair {v : E d → ℝ} (hv : MemLp v 2 (volume.restrict U)) :
      inner ℝ (hf.toLp f) (hv.toLp v) = ∫ x in U, f x * v x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hv.coeFn_toLp] with x hx h'x
    simp [hx, h'x, mul_comm]
  have hc : Tendsto (fun _ : ℕ => hf.toLp f) atTop (𝓝 (hf.toLp f)) := tendsto_const_nhds
  have ht := hc.inner (𝕜 := ℝ) hap
  simpa only [hpair] using ht

private lemma tested_spatial_inequality {U : Set (E d)} {f w : E d → ℝ}
    {D G : Fin d → E d → ℝ} (hf : MemLp f 2 (volume.restrict U))
    (hw : MemLp w 2 (volume.restrict U)) (hD : ∀ i, MemLp (D i) 2 (volume.restrict U))
    (hG : ∀ i, MemLp (G i) 2 (volume.restrict U))
    (hpos : ∀ i x, 0 ≤ D i x * G i x)
    (heq : ∀ η : E d → ℝ, IsTestFunctionOn univ η →
      (∫ x in U, f x * η x) + ∑ i, ∫ x in U, D i x * partialDeriv i η x = 0)
    {η : ℕ → E d → ℝ} (hη : ∀ k, IsTestFunctionOn univ (η k))
    (hlim : Tendsto (fun k => eLpNorm (η k - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hlimD : ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (η k) - G i) 2 (volume.restrict U))
      atTop (𝓝 0)) :
    (∫ x in U, f x * w x) ≤ 0 := by
  have ht := pairing_limit hf hw (fun k => (smooth_test_memLp (hη k)).1) hlim
  have htD (i : Fin d) := pairing_limit (hD i) (hG i)
    (fun k => (smooth_test_memLp (hη k)).2 i) (hlimD i)
  have he := ht.add (tendsto_finsetSum Finset.univ (fun i _ => htD i))
  have hzero := tendsto_nhds_unique he (tendsto_const_nhds.congr fun k => (heq (η k) (hη k)).symm)
  have hsum : 0 ≤ ∑ i, ∫ x in U, D i x * G i x :=
    Finset.sum_nonneg fun i _ => integral_nonneg (hpos i)
  linarith


private lemma perturb_memLp (hP : P.Hypotheses) {χ} {s : State d} (hs : P.IsWeakSolution χ s) :
    MemLp (fun y : ℝ × E d => P.perturb (s.z y.1 y.2)) 2
      (volume.restrict (cylinder P.T P.dom.carrier)) := by
  have := cylinder_finite P.dom P.T
  have hd : 0 < d := by rcases hP.dim with hd | hd <;> omega
  obtain ⟨K, hK⟩ := hP.perturb_lipschitz
  obtain ⟨C, hC⟩ := perturb_bound hP
  refine (memLp_top_of_bound (hK.continuous.comp_aestronglyMeasurable
    (hs.z_grad ⟨0, hd⟩).1.aestronglyMeasurable) C ?_).mono_exponent le_top
  filter_upwards [hs.z_bounds] with y hy
  exact (Real.norm_eq_abs _).trans_le (hC _ hy)

private lemma repack_spatial_equation (hP : P.Hypotheses) {χ} {s : State d}
    (hs : P.IsWeakSolution χ s) {F : ℝ × E d → ℝ}
    (hF : MemLp F 2 (volume.restrict (cylinder P.T P.dom.carrier)))
    (hFeq : ∀ y : ℝ × E d, F y = P.perturb (s.z y.1 y.2) - P.ι y.1 y.2 +
      P.Ψ (y.2, s.φ y.1 y.2, strain s.Du y.1 y.2) + P.beta (s.z y.1 y.2)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), ∀ η : E d → ℝ, IsTestFunctionOn univ η →
      (∫ x in P.dom.carrier, (s.zt t x + F (t, x)) * η x) +
      ∑ i, ∫ x in P.dom.carrier, s.Dz i t x * partialDeriv i η x = 0 := by
  let ν := volume.restrict P.dom.carrier
  have hDz := ae_all_iff.mpr (fun i => memLp_two_slices P.dom P.T (hs.z_grad i).2.1)
  filter_upwards [hs.z_eq, memLp_two_slices P.dom P.T hs.z_time.1,
    memLp_two_slices P.dom P.T hF, memLp_two_slices P.dom P.T hs.beta_memLp,
    memLp_two_slices P.dom P.T (perturb_memLp hP hs), hDz] with t ht hg hFt hβ hπ hD
  intro η hη
  obtain ⟨hηL, hηD⟩ := smooth_test_memLp (U := P.dom.carrier) hη
  let A (x : E d) := (s.zt t x + F (t, x)) * η x
  let B (x : E d) := ∑ i, s.Dz i t x * partialDeriv i η x
  let C (x : E d) := (P.ι t x - P.Ψ (x, s.φ t x, strain s.Du t x)) * η x
  have hA : Integrable A ν := (hg.add hFt).integrable_mul hηL
  have hB_i (i : Fin d) : Integrable (fun x => s.Dz i t x * partialDeriv i η x) ν :=
    (hD i).integrable_mul (hηD i)
  have hB : Integrable B ν := integrable_finsetSum _ (fun i _ => hB_i i)
  have hC : Integrable C ν := by
    have he : C = fun x => (P.perturb (s.z t x) + P.beta (s.z t x) - F (t, x)) * η x := by
      funext x
      simp only [C, hFeq]
      ring
    rw [he]
    exact ((hπ.add hβ).sub hFt).integrable_mul hηL
  have heq : ∫ x, (A x + B x) + C x ∂ν = ∫ x, C x ∂ν := by
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (ht η hη)
    simp only [A, B, C, hFeq]
    ring
  rw [integral_add (hA.fun_add hB) hC] at heq
  have hab : ∫ x, A x + B x ∂ν = 0 := by linarith
  rw [integral_add hA hB, show (∫ x, B x ∂ν) = _ from
      integral_finsetSum _ (fun i _ => hB_i i)] at hab
  exact hab


private lemma intervalTest_deriv_bound (l u : ℝ) :
    ∃ C ≥ 0, ∀ r : ℝ, ‖deriv (intervalTest l u) r‖ ≤ C := by
  have hW : ContDiff ℝ ∞ (intervalTest l u) :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hs : HasCompactSupport (deriv (intervalTest l u)) := by
    apply (isCompact_Icc (a := min u (l - 1)) (b := max (u + 1) l)).of_isClosed_subset
      (isClosed_tsupport _)
    apply closure_minimal _ isClosed_Icc
    intro r hr
    by_contra hn
    have hloc : (intervalTest l u) =ᶠ[𝓝 r] fun _ => intervalTest l u r := by
      rcases not_and_or.mp (show ¬ (min u (l - 1) ≤ r ∧ r ≤ max (u + 1) l) from hn) with h | h
      · have hr' := lt_of_not_ge h
        filter_upwards [Iio_mem_nhds hr'] with x hx
        have hzero (s : ℝ) (h : s < min u (l - 1)) : intervalTest l u s = -1 := by
          rw [intervalTest, Real.smoothTransition.zero_of_nonpos
            (sub_nonpos.mpr (h.le.trans (min_le_left _ _))),
            Real.smoothTransition.one_of_one_le (by linarith [h.le.trans (min_le_right _ _)])]
          norm_num
        exact (hzero x hx).trans (hzero r hr').symm
      · have hr' := lt_of_not_ge h
        filter_upwards [Ioi_mem_nhds hr'] with x hx
        have hone (s : ℝ) (h : max (u + 1) l < s) : intervalTest l u s = 1 := by
          rw [intervalTest, Real.smoothTransition.one_of_one_le
            (by linarith [(le_max_left (u + 1) l).trans h.le]),
            Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_max_right _ _).trans h.le)),
            sub_zero]
        exact (hone x hx).trans (hone r hr').symm
    exact hr (by simpa using hloc.deriv_eq)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous (hW.continuous_deriv (by simp))
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

private lemma smooth_composition_approximation (D : C2Domain d) {f : E d → ℝ}
    {g : Fin d → E d → ℝ} (hf : MemLp f 2 (volume.restrict D.carrier))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict D.carrier))
    (hd : ∀ i, IsWeakPartialDerivOn D.carrier i f (g i))
    {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) {C : ℝ} (hC : 0 ≤ C)
    (hCbound : ∀ r, ‖deriv W r‖ ≤ C) :
    (∀ i, MemLp (fun x => deriv W (f x) * g i x) 2 (volume.restrict D.carrier)) ∧
      ∃ η : ℕ → E d → ℝ, (∀ k, IsTestFunctionOn univ (η k)) ∧
        Tendsto (fun k => eLpNorm (η k - W ∘ f) 2 (volume.restrict D.carrier)) atTop (𝓝 0) ∧
        ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (η k) - fun x => deriv W (f x) * g i x) 2
          (volume.restrict D.carrier)) atTop (𝓝 0) := by
  let U := D.carrier
  let μ := volume.restrict U
  have hU := domain_open D
  obtain ⟨p, hp, hp0, hp1⟩ := smooth_spatial_approximation D hf hg hd
  obtain ⟨n, hn, hnlim⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hp0).exists_seq_tendsto_ae
  have hW' : Continuous (deriv W) := hW.continuous_deriv (by simp)
  let a (k : ℕ) (x : E d) := deriv W (p (n k) x)
  let b (x : E d) := deriv W (f x)
  have ha (k : ℕ) : AEStronglyMeasurable (a k) μ :=
    (hW'.comp (hp (n k)).1.continuous).aestronglyMeasurable
  have hb : AEStronglyMeasurable b μ := hW'.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hbmem : MemLp b ∞ μ := memLp_top_of_bound hb C (ae_of_all _ fun _ => hCbound _)
  have hamem (k : ℕ) : MemLp (a k) ∞ μ :=
    memLp_top_of_bound (ha k) C (ae_of_all _ fun _ => hCbound _)
  have hG (i : Fin d) : MemLp (b * g i) 2 μ := hbmem.mul (hg i)
  have hdiff (i : Fin d) (k : ℕ) : MemLp (a k * g i - b * g i) 2 μ :=
    ((hamem k).mul (hg i)).sub (hG i)
  have hlimB (i : Fin d) :
      Tendsto (fun k => eLpNorm (a k * g i - b * g i) 2 μ) atTop (𝓝 0) := by
    refine tendsto_L2_of_dominated (hdiff i) ((hg i).const_smul (2 * C)) ?_ ?_
    · intro k
      exact ae_of_all _ fun x => by
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ← sub_mul, norm_mul,
          Real.norm_of_nonneg (by positivity : 0 ≤ 2 * C)]
        exact mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (by linarith [hCbound (p (n k) x), hCbound (f x)]))
          (norm_nonneg _)
    · filter_upwards [hnlim] with x hx
      have h := ((hW'.tendsto (f x)).comp hx).mul
        (show Tendsto (fun _ : ℕ => g i x) atTop (𝓝 (g i x)) from tendsto_const_nhds)
      have hconst : Tendsto (fun _ : ℕ => b x * g i x) atTop (𝓝 (b x * g i x)) :=
        tendsto_const_nhds
      simpa only [Function.comp_def, a, b, Pi.sub_apply, Pi.mul_apply, sub_self] using h.sub hconst
  obtain ⟨R, hR⟩ := D.isBounded.closure.subset_ball (0 : E d)
  obtain ⟨ξ, hξ, _, hξsupp, hξone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) Metric.isOpen_ball isClosed_closure hR
  have hξc : HasCompactSupport ξ := by
    apply (isCompact_closedBall (0 : E d) R).of_isClosed_subset (isClosed_tsupport _)
    rw [tsupport, hξsupp]
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  let η (k : ℕ) (x : E d) := ξ x * W (p (n k) x)
  have hη (k : ℕ) : IsTestFunctionOn univ (η k) :=
    ⟨hξ.mul (hW.comp (hp (n k)).1), hξc.mul_right, subset_univ _⟩
  have hηeq (k : ℕ) {x : E d} (hx : x ∈ U) : η k =ᶠ[𝓝 x] W ∘ p (n k) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [η, (hξone y).mp (subset_closure hy)]
  refine ⟨hG, η, hη, ?_, fun i => ?_⟩
  · have hz := hp0.comp hn.tendsto_atTop
    have ht := ENNReal.Tendsto.const_mul hz (Or.inr (ENNReal.ofReal_ne_top (r := C)))
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      (fun k => ?_)
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
      ((hη k).1.continuous.aestronglyMeasurable.sub (hW.continuous.comp_aestronglyMeasurable
        hf.aestronglyMeasurable))
    have hlip : LipschitzWith ⟨C, hC⟩ W := by
      apply lipschitzWith_of_nnNorm_deriv_le (hW.differentiable (by simp))
      exact fun r => NNReal.coe_le_coe.mp (hCbound r)
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    rw [Pi.sub_apply, (hηeq k hx).eq_of_nhds, Function.comp_apply,
      ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hlip.norm_sub_le _ _)
  · have hlimA := L2_mul_tendsto hC ha
      (fun k => ((hp (n k)).1.continuous_fderiv (by simp)
        |>.clm_apply continuous_const |>.aestronglyMeasurable).sub (hg i).aestronglyMeasurable)
      (fun _ _ => hCbound _) ((hp1 i).comp hn.tendsto_atTop)
    have ht := hlimA.add (hlimB i)
    rw [add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      (fun k => ?_)
    refine le_trans ?_ (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    apply le_of_eq
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    have he := (hηeq k hx).fderiv_eq (𝕜 := ℝ)
    have hderiv : partialDeriv i (η k) x = a k x * partialDeriv i (p (n k)) x := by
      unfold partialDeriv
      rw [he, ((hW.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
        ((hp (n k)).1.differentiable (by simp) x).hasFDerivAt).fderiv]
      simp [a, smul_eq_mul]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, hderiv]
    unfold partialDeriv b
    ring

private lemma damage_comparison (hP : P.Hypotheses) {χ} {s : State d}
    (hs : P.IsWeakSolution χ s) {l u C : ℝ} (hlu : l ≤ u)
    (hC : ∀ᵐ y : ℝ × E d ∂volume.restrict (cylinder P.T P.dom.carrier),
      ∀ r ∈ Ioo (0 : ℝ) 1, ∀ a e, |P.perturb r - P.ι y.1 y.2 + P.Ψ (y.2, a, e)| ≤ C)
    (hinit : ∀ᵐ x ∂volume.restrict P.dom.carrier, l ≤ P.z₀ x ∧ P.z₀ x ≤ u)
    (hlo : ∀ r ∈ Ioc 0 l, P.beta r < -(C + 1))
    (hhi : ∀ r ∈ Ico u 1, C + 1 < P.beta r) :
    ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier), l ≤ s.z y.1 y.2 ∧ s.z y.1 y.2 ≤ u := by
  let F (y : ℝ × E d) := P.perturb (s.z y.1 y.2) - P.ι y.1 y.2 +
    P.Ψ (y.2, s.φ y.1 y.2, strain s.Du y.1 y.2) + P.beta (s.z y.1 y.2)
  have hF : MemLp F 2 (volume.restrict (cylinder P.T P.dom.carrier)) :=
    (residual_integrable P hP hs hC).add hs.beta_memLp
  refine separation_of_tested_equation P hP hs hlu hinit hF ?_ ?_
  · filter_upwards [hC, hs.z_bounds] with y hy hz
    have ha := abs_le.mp (hy _ hz (s.φ y.1 y.2) (strain s.Du y.1 y.2))
    constructor
    · intro hl
      dsimp [F]
      linarith [hlo _ ⟨hz.1, hl.le⟩]
    · intro hu
      dsimp [F]
      linarith [hhi _ ⟨hu.le, hz.2⟩]
  · have hd : 0 < d := by rcases hP.dim with hd | hd <;> omega
    have hD := ae_all_iff.mpr (fun i => memLp_two_slices P.dom P.T (hs.z_grad i).2.1)
    have hweak := ae_all_iff.mpr (fun i => (hs.z_grad i).2.2)
    filter_upwards [repack_spatial_equation hP hs hF (fun _ => rfl),
      memLp_two_slices P.dom P.T (hs.z_grad ⟨0, hd⟩).1,
      memLp_two_slices P.dom P.T hs.z_time.1, memLp_two_slices P.dom P.T hF, hD, hweak]
      with t ht hz hg hFt hDt hDw
    let W := intervalTest l u
    let G (i : Fin d) (x : E d) := deriv W (s.z t x) * s.Dz i t x
    have hW : ContDiff ℝ ∞ W :=
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).sub
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
    have hmono : Monotone W := fun a b hab =>
      sub_le_sub (Real.smoothTransition.monotone (sub_le_sub_right hab u))
        (Real.smoothTransition.monotone (sub_le_sub_left hab l))
    have hpos (i : Fin d) (x : E d) : 0 ≤ s.Dz i t x * G i x := by
      dsimp only [G]
      rw [← mul_assoc, mul_comm (s.Dz i t x), mul_assoc, ← pow_two]
      exact mul_nonneg hmono.deriv_nonneg (sq_nonneg _)
    have hWmem : MemLp (fun x => W (s.z t x)) 2 (volume.restrict P.dom.carrier) := by
      have : IsFiniteMeasure (volume.restrict P.dom.carrier) := ⟨by
        simpa using P.dom.isBounded.measure_lt_top (μ := volume)⟩
      exact (memLp_top_of_bound (hW.continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable)
        1 (ae_of_all _ fun _ => intervalTest_bound l u _)).mono_exponent le_top
    obtain ⟨C', hC', hC'bound⟩ := intervalTest_deriv_bound l u
    obtain ⟨hG, η, hη, hlim, hlimD⟩ :=
      smooth_composition_approximation P.dom hz hDt hDw hW hC' hC'bound
    exact tested_spatial_inequality (hg.add hFt) hWmem hDt hG hpos ht hη hlim hlimD

end Helpers

/-- **Strict separation of the damage from 0 and 1** (Cavalleri and Miranville,
Proposition 2.8). Let the model `P` satisfy the hypotheses (H1)–(H9) (`Model.Hypotheses`). For
every `R` there are constants `0 < r₁ ≤ r₂ < 1` such that every weak solution `s`
(`Model.IsWeakSolution`) for a control `χ` with `Model.ControlBound R χ` has
`r₁ ≤ z ≤ r₂` almost everywhere in `Q`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), 219–245, arXiv:2503.17049v1,
Proposition 2.8. -/
public theorem weakSolution_damage_separation {d : ℕ} (P : Model d) (hP : P.Hypotheses) :
    ∀ R : ℝ, ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ ≤ r₂ ∧ r₂ < 1 ∧
      ∀ (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d),
        P.ControlBound R χ → P.IsWeakSolution χ s →
          ∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), r₁ ≤ s.z y.1 y.2 ∧ s.z y.1 y.2 ≤ r₂
    := by
  intro R
  obtain ⟨a, b, ha, hb, hinit⟩ := hP.z₀_bounds
  obtain ⟨C, hC⟩ := source_bound hP
  obtain ⟨r₁, r₂, hr₁, hr₁a, horder, hbr₂, hr₂, hlo, hhi⟩ :=
    choose_barriers hP ha hb (C + 1)
  refine ⟨r₁, r₂, hr₁, horder, hr₂, ?_⟩
  intro χ s _ hs
  apply damage_comparison hP hs horder hC
  · exact hinit.mono fun _ hx => ⟨hr₁a.trans hx.1, hx.2.trans hbr₂⟩
  · exact hlo
  · exact hhi

end WantedExt.Biology.CancerGenomics.LactateDamageControlWanted
