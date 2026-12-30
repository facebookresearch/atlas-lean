/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.Surface
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An adjustable trace estimate for the injection boundary

On each compact patch use a ball of inward directions. Averaging at depth `t` costs
`1/t`, by the cap bound. Parametrizing a segment by `t = r s²` cancels this cost against
the square of the speed in the gradient term.
-/

open MeasureTheory Set Filter Topology Metric
open scoped Pointwise ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (surfaceMeasure)

namespace Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization

noncomputable section

variable {n : ℕ} {Ω P D : Set (E n)} {R a C : ℝ}

private structure Patch (Ω P D : Set (E n)) (R a : ℝ) : Prop where
  dim : n ≠ 0
  compact : IsCompact P
  dirs : IsCompact D
  mass : 0 < volume.real D
  radius : 0 < R
  bound : ∀ v ∈ D, ‖v‖ < R
  depth : 0 < a
  inside : ∀ x ∈ P, ∀ v ∈ D, ∀ t ∈ Ioc 0 a, x + t • v ∈ Ω

private theorem patch_at (h : IsSmoothBoundedDomain Ω) (p : E n) (hp : p ∈ frontier Ω) :
    ∃ P ∈ 𝓝[frontier Ω] p, ∃ D R a, Patch Ω P D R a := by
  obtain ⟨ρ, hρ, he, hr⟩ := h.exists_definingFunction
  have hz : ∀ x ∈ frontier Ω, ρ x = 0 := by
    rw [he]
    exact frontier_lt_subset_eq hρ.continuous continuous_const
  let L := fderiv ℝ ρ p
  have hn : L.toLinearMap ≠ 0 := fun e => hr p (hz p hp)
    (ContinuousLinearMap.ext fun y => LinearMap.congr_fun e y)
  have hd : Module.finrank ℝ (LinearMap.ker L.toLinearMap) + 1 = n := by
    simpa [E] using Module.Dual.finrank_ker_add_one_of_ne_zero hn
  obtain ⟨u, hu⟩ := LinearMap.surjective_iff_ne_zero.mpr hn (-1)
  change fderiv ℝ ρ p u = -1 at hu
  have hc := hρ.continuous_fderiv (by simp)
  have hneg : ∀ᶠ z : (E n × E n) × ℝ in 𝓝 ((p, u), 0),
      fderiv ℝ ρ (z.1.1 + z.2 • z.1.2) z.1.2 < 0 := by
    have cont : Continuous fun z : (E n × E n) × ℝ =>
        fderiv ℝ ρ (z.1.1 + z.2 • z.1.2) z.1.2 := by fun_prop
    exact cont.continuousAt.eventually (gt_mem_nhds (by simp [hu]))
  rw [nhds_prod_eq, nhds_prod_eq, eventually_prod_iff] at hneg
  obtain ⟨q, hq, b, hb, hqb⟩ := hneg
  obtain ⟨U, hU, V, hV, huv⟩ := eventually_prod_iff.mp hq
  obtain ⟨d, hd', hdU⟩ := nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨e, he', heV⟩ := nhds_basis_closedBall.mem_iff.mp hV
  obtain ⟨a, ha, hab⟩ := nhds_basis_closedBall.mem_iff.mp hb
  let D := closedBall u e
  obtain ⟨R, hR⟩ := (isCompact_closedBall u e).isBounded.subset_ball 0
  have hpos : 0 < volume.real D := ENNReal.toReal_pos
    (ne_of_gt ((isOpen_ball.measure_pos volume ⟨u, mem_ball_self he'⟩).trans_le
      (measure_mono ball_subset_closedBall))) (isCompact_closedBall _ _).measure_lt_top.ne
  refine ⟨closedBall p d ∩ frontier Ω, inter_mem (mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds _ hd')) self_mem_nhdsWithin, D, R, a, by omega,
    (isCompact_closedBall _ _).inter_right isClosed_frontier, isCompact_closedBall _ _, hpos,
    (dist_nonneg.trans_lt (mem_ball.mp (hR (mem_closedBall_self he'.le)))),
    fun v hv => by simpa [mem_ball] using hR hv, ha, ?_⟩
  rintro x ⟨hx, hxf⟩ v hv t ⟨ht, hta⟩
  let f := fun s : ℝ => ρ (x + s • v)
  obtain ⟨s, hs, hder⟩ := exists_hasDerivAt_eq_slope f
    (fun s => fderiv ℝ ρ (x + s • v) v) ht
    (hρ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    (fun s _ => by
      have hline : HasDerivAt (fun l : ℝ => x + l • v) v s := by
        simpa using ((hasDerivAt_id' s).smul_const v).const_add x
      exact ((hρ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s hline)
  have hs' : s ∈ closedBall (0 : ℝ) a := by
    simpa [mem_closedBall, Real.dist_eq, abs_of_pos hs.1] using hs.2.le.trans hta
  have hlt : fderiv ℝ ρ (x + s • v) v < 0 := hqb (huv (hdU hx) (heV hv)) (hab hs')
  rw [hder, div_lt_iff₀ (sub_pos.mpr ht), zero_mul] at hlt
  rw [he]
  simpa [f, hz x hxf] using hlt

private def pairMeasure (Ω P D : Set (E n)) :=
  ((surfaceMeasure Ω).restrict P).prod (volume.restrict D)

private theorem shifted (H : Patch Ω P D R a) (ho : IsOpen Ω) {t : ℝ} (ht : t ∈ Ioc 0 a)
    {f : E n → ℝ} (hi : IntegrableOn f Ω) (hf : 0 ≤ f) {x : E n} (hx : x ∈ P) :
    (∫ v in D, f (x + t • v)) ≤
      (t ^ n)⁻¹ * ∫ y in Ω, (ball x (t * R)).indicator f y := by
  let B := ball x (t * R)
  have hsub : t • D ⊆ (fun y => x + y) ⁻¹' (Ω ∩ B) := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨H.inside x hx v hv t ht, ?_⟩
    rw [show B = ball x (t * R) from rfl, mem_ball, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_lt_mul_of_pos_left (H.bound v hv) ht.1
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun y => f (x + y)) D ht.1,
    smul_eq_mul, show Module.finrank ℝ (E n) = n by simp [E],
    setIntegral_indicator measurableSet_ball]
  apply mul_le_mul_of_nonneg_left _ (by have := ht.1; positivity)
  let e := MeasurableEquiv.addLeft x
  have hm : MeasurePreserving (fun y => x + y) volume volume := measurePreserving_add_left volume x
  rw [← hm.setIntegral_preimage_emb e.measurableEmbedding f (Ω ∩ ball x (t * R))]
  refine setIntegral_mono_set (f := fun y => f (x + y)) ?_ (.of_forall fun y => hf (x + y))
    (.of_forall fun _ hy => hsub hy)
  exact ((hi.integrable_indicator ho.measurableSet).comp_add_left x).integrableOn.congr_fun
    (fun y hy => indicator_of_mem hy.1 _) ((ho.measurableSet.inter measurableSet_ball).preimage
      hm.measurable)

private theorem average [IsFiniteMeasure (surfaceMeasure Ω)] (H : Patch Ω P D R a)
    (ho : IsOpen Ω) (hb : ∀ y r, 0 < r → (surfaceMeasure Ω).real (ball y r) ≤ C * r ^ (n - 1))
    (hc : 0 ≤ C) {t : ℝ} (ht : t ∈ Icc 0 a) {f : E n → ℝ} (hi : IntegrableOn f Ω)
    (hf : 0 ≤ f) (hfc : Continuous f) :
    t * (∫ z, f (z.1 + t • z.2) ∂pairMeasure Ω P D) ≤
      C * R ^ (n - 1) * ∫ y in Ω, f y := by
  have hR := H.radius
  have hi₀ : 0 ≤ ∫ y in Ω, f y := integral_nonneg hf
  rcases ht.1.eq_or_lt with he | hpos
  · rw [← he, zero_mul]; positivity
  let S := (surfaceMeasure Ω).restrict P
  let μ := volume.restrict Ω
  let k := fun (x y : E n) => (ball x (t * R)).indicator f y
  have hk : Integrable (Function.uncurry k) (S.prod μ) := by
    have hi' : Integrable f μ := hi
    exact (hi'.comp_snd S).indicator (show MeasurableSet
      {z : E n × E n | dist z.2 z.1 < t * R} from
        (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet)
  have huv : Integrable (fun z : E n × E n => f (z.1 + t • z.2)) (pairMeasure Ω P D) := by
    rw [pairMeasure, Measure.prod_restrict]
    exact (show Continuous (fun z : E n × E n => f (z.1 + t • z.2)) by fun_prop).continuousOn
      |>.integrableOn_compact (H.compact.prod H.dirs)
  rw [pairMeasure, integral_prod _ huv]
  have hkj : (∫ x, ∫ y, k x y ∂μ ∂S) ≤ C * (t * R) ^ (n - 1) * ∫ y in Ω, f y := by
    rw [integral_integral_swap hk, ← integral_const_mul]
    refine integral_mono hk.integral_prod_right (hi.const_mul _) fun y => ?_
    have hsym : (fun x => k x y) = (ball y (t * R)).indicator (fun _ => f y) := by
      ext x
      simp [k, indicator, mem_ball, dist_comm]
    rw [hsym, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
      measureReal_restrict_apply measurableSet_ball]
    exact mul_le_mul_of_nonneg_right ((measureReal_mono inter_subset_left).trans
      (hb y _ (by positivity))) (hf y)
  calc
    _ ≤ t * ∫ x, (t ^ n)⁻¹ * ∫ y, k x y ∂μ ∂S := by
      refine mul_le_mul_of_nonneg_left (integral_mono_ae huv.integral_prod_left
        (hk.integral_prod_left.const_mul _) ?_) hpos.le
      filter_upwards [ae_restrict_mem H.compact.measurableSet] with x hx
      exact shifted H ho ⟨hpos, ht.2⟩ hi hf hx
    _ ≤ t * ((t ^ n)⁻¹ * (C * (t * R) ^ (n - 1) * ∫ y in Ω, f y)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkj (by positivity)) hpos.le
    _ = _ := by
      rw [← mul_pow_sub_one H.dim t, mul_pow]
      field_simp

private def energy (w : E n → ℝ) (x : E n) := ∑ i, partialDeriv i w x ^ 2

private theorem directional (w : E n → ℝ) (x v : E n) :
    (fderiv ℝ w x v) ^ 2 ≤ ‖v‖ ^ 2 * energy w x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have he : fderiv ℝ w x v = ∑ i, v i * partialDeriv i w x := by
    exact (congrArg (fderiv ℝ w x) (b.sum_repr v)).symm.trans (by
      simp [b, map_sum, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
        smul_eq_mul, partialDeriv])
  rw [he, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem segment {w : E n → ℝ} (hw : ContDiff ℝ ∞ w) (x v : E n) (hv : ‖v‖ < R)
    (r : ℝ) : w x ^ 2 ≤ 2 * w (x + r • v) ^ 2 +
      8 * r ^ 2 * R ^ 2 * ∫ s in Icc (0 : ℝ) 1, s ^ 2 * energy w (x + (r * s ^ 2) • v) := by
  let γ := fun s : ℝ => x + (r * s ^ 2) • v
  let d := fun s : ℝ => (r * (2 * s)) * fderiv ℝ w (γ s) v
  have hd : ∀ s, HasDerivAt (w ∘ γ) (d s) s := by
    intro s
    have hl : HasDerivAt γ ((r * (2 * s)) • v) s := by
      simpa [γ] using ((((hasDerivAt_id' s).pow 2).const_mul r).smul_const v).const_add x
    simpa [d, smul_eq_mul] using
      (((hw.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s hl)
  have hdf := hw.continuous_fderiv (by simp)
  have hd' : Continuous d := by unfold d γ; fun_prop
  have hE : Continuous (energy w) := by unfold energy partialDeriv; fun_prop
  have heq : ∫ s in Icc (0 : ℝ) 1, d s = w (x + r • v) - w x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        (hd'.intervalIntegrable _ _)]
    simp [γ]
  have hint : IntegrableOn (fun s => s ^ 2 * energy w (γ s)) (Icc 0 1) :=
    (show Continuous (fun s => s ^ 2 * energy w (γ s)) by unfold γ; fun_prop).integrableOn_Icc
  have hbound : (∫ s in Icc (0 : ℝ) 1, -w x * d s) ≤
      ∫ s in Icc (0 : ℝ) 1, (w x ^ 2 / 4 + 4 * r ^ 2 * R ^ 2 * (s ^ 2 * energy w (γ s))) := by
    refine integral_mono (hd'.integrableOn_Icc.const_mul _) ((integrable_const _).add
      (hint.const_mul _)) fun s => ?_
    have hdir := directional w (γ s) v
    have hh : 0 ≤ energy w (γ s) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hv' := hdir.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (norm_nonneg _) hv.le 2) hh)
    have hb : d s ^ 2 ≤ 4 * r ^ 2 * R ^ 2 * (s ^ 2 * energy w (γ s)) := by
      unfold d
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hv' (sq_nonneg _)).trans_eq (by ring)
    nlinarith [sq_nonneg (w x + 2 * d s)]
  rw [integral_const_mul, heq, integral_add (integrable_const _) (hint.const_mul _),
    integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc, integral_const_mul,
    smul_eq_mul] at hbound
  norm_num at hbound
  unfold γ at hbound
  nlinarith [sq_nonneg (w x - 2 * w (x + r • v))]

private def Estimate (Ω P : Set (E n)) : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ r ∈ Ioc 0 a, ∀ w : E n → ℝ, ContDiff ℝ ∞ w →
    r * (∫ x in P, w x ^ 2 ∂surfaceMeasure Ω) ≤
      C * ((∫ x in Ω, w x ^ 2) + r ^ 2 * ∫ x in Ω, energy w x)

set_option maxHeartbeats 600000 in
-- Fubini here involves three different restricted measures and two product spaces.
private theorem on_patch [IsFiniteMeasure (surfaceMeasure Ω)] (H : Patch Ω P D R a)
    (h : IsSmoothBoundedDomain Ω) : Estimate Ω P := by
  obtain ⟨C, hC, hb⟩ := (surface_bound h).2
  have ho : IsOpen Ω := by
    obtain ⟨ρ, hρ, he, _⟩ := h.exists_definingFunction
    rw [he]; exact isOpen_lt hρ.continuous continuous_const
  let K := C * R ^ (n - 1)
  have hR := H.radius
  have hK : 0 ≤ K := by unfold K; positivity
  have hm := H.mass
  refine ⟨a, ((2 + 8 * R ^ 2) * K) / volume.real D, H.depth, by positivity, ?_⟩
  intro r hr w hw
  have hpos := hr.1
  have hdf := hw.continuous_fderiv (by simp)
  have hE : Continuous (energy w) := by unfold energy partialDeriv; fun_prop
  have he₀ : 0 ≤ energy w := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let ν := pairMeasure Ω P D
  let I := Icc (0 : ℝ) 1
  let J := volume.restrict I
  have : IsFiniteMeasure (volume.restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]; exact H.dirs.measure_lt_top⟩
  have : IsFiniteMeasure ν := by unfold ν pairMeasure; infer_instance
  have hi (f : E n → ℝ) (hf : Continuous f) : IntegrableOn f Ω :=
    (hf.continuousOn.integrableOn_compact h.isBounded.isCompact_closure).mono_set subset_closure
  let g := fun (z : E n × E n) (s : ℝ) => s ^ 2 * energy w (z.1 + (r * s ^ 2) • z.2)
  have hg : Integrable (Function.uncurry g) (ν.prod J) := by
    have hg' : Continuous (Function.uncurry g) := by unfold Function.uncurry g; fun_prop
    unfold ν pairMeasure J
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact hg'.continuousOn.integrableOn_compact ((H.compact.prod H.dirs).prod isCompact_Icc)
  have hg' : r * (∫ z, ∫ s, g z s ∂J ∂ν) ≤ K * ∫ x in Ω, energy w x := by
    rw [integral_integral_swap hg, ← integral_const_mul]
    have hle : (∫ s, r * ∫ z, g z s ∂ν ∂J) ≤ ∫ _s, K * (∫ x in Ω, energy w x) ∂J := by
      refine integral_mono_ae (hg.integral_prod_right.const_mul _) (integrable_const _) ?_
      filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with s hs
      have ht : r * s ^ 2 ∈ Icc 0 a := ⟨by positivity, (mul_le_of_le_one_right hpos.le
        (pow_le_one₀ hs.1 hs.2)).trans hr.2⟩
      unfold g
      rw [integral_const_mul, ← mul_assoc]
      exact average H ho hb hC ht (hi _ hE) he₀ hE
    simpa [J, I, integral_const, Real.volume_real_Icc] using hle
  have hw' : Continuous (fun x => w x ^ 2) := hw.continuous.pow 2
  have hu := average H ho hb hC (show r ∈ Icc 0 a from ⟨hr.1.le, hr.2⟩)
    (hi _ hw') (fun _ => sq_nonneg _) hw'
  have hv : Integrable (fun z : E n × E n => w (z.1 + r • z.2) ^ 2) ν := by
    unfold ν pairMeasure
    rw [Measure.prod_restrict]
    have hcomp : Continuous (fun z : E n × E n => w (z.1 + r • z.2) ^ 2) :=
      hw'.comp (continuous_fst.add ((continuous_const (y := r)).smul continuous_snd))
    exact hcomp.continuousOn.integrableOn_compact (H.compact.prod H.dirs)
  have hx : Integrable (fun z : E n × E n => w z.1 ^ 2) ν :=
    Integrable.comp_fst (hw'.continuousOn.integrableOn_compact (μ := surfaceMeasure Ω)
      H.compact) (volume.restrict D)
  have hmain : (∫ z, w z.1 ^ 2 ∂ν) ≤ ∫ z, 2 * w (z.1 + r • z.2) ^ 2 +
      8 * r ^ 2 * R ^ 2 * (∫ s, g z s ∂J) ∂ν := by
    refine integral_mono_ae hx ((hv.const_mul _).add (hg.integral_prod_left.const_mul _)) ?_
    have hz' : ∀ᵐ z ∂ν, z.2 ∈ D :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem H.dirs.measurableSet)
    filter_upwards [hz'] with z hz
    exact segment hw _ _ (H.bound _ hz) r
  have hval : (∫ z, w z.1 ^ 2 ∂ν) = volume.real D * ∫ x in P, w x ^ 2 ∂surfaceMeasure Ω := by
    unfold ν pairMeasure
    rw [integral_prod _ hx]
    simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, integral_const_mul]
  have hgi : Integrable (fun z => ∫ s, g z s ∂J) ν := hg.integral_prod_left
  rw [hval, integral_add (hv.const_mul 2) (hgi.const_mul (8 * r ^ 2 * R ^ 2)),
    integral_const_mul, integral_const_mul] at hmain
  have hW : 0 ≤ ∫ x in Ω, w x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hG : 0 ≤ ∫ x in Ω, energy w x := integral_nonneg he₀
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  change r * (∫ z, w (z.1 + r • z.2) ^ 2 ∂ν) ≤ K * (∫ x in Ω, w x ^ 2) at hu
  linarith only [mul_le_mul_of_nonneg_left hmain hpos.le, hu,
    mul_le_mul_of_nonneg_left hg' (show 0 ≤ 8 * r ^ 2 * R ^ 2 by positivity),
    mul_nonneg (mul_nonneg (sq_nonneg R) hK) hW,
    mul_nonneg (mul_nonneg (sq_nonneg r) hK) hG]

private theorem on_frontier [IsFiniteMeasure (surfaceMeasure Ω)] (h : IsSmoothBoundedDomain Ω) :
    Estimate Ω (frontier Ω) := by
  have hc := h.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  have hint (w : E n → ℝ) (hw : ContDiff ℝ ∞ w) :
      Integrable (fun x => w x ^ 2) (surfaceMeasure Ω) := by
    have he : (surfaceMeasure Ω).restrict (frontier Ω) = surfaceMeasure Ω := by
      rw [surfaceMeasure, Measure.restrict_smul, Measure.restrict_restrict_of_subset Subset.rfl]
    rw [← he]
    exact (hw.continuous.pow 2).continuousOn.integrableOn_compact hc
  refine hc.induction_on (p := Estimate Ω) ?_ ?_ ?_ ?_
  · exact ⟨1, 0, zero_lt_one, le_rfl, by simp⟩
  · rintro s t hst ⟨a, C, ha, hC, hq⟩
    refine ⟨a, C, ha, hC, fun r hr w hw => le_trans ?_ (hq r hr w hw)⟩
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (hint w hw).integrableOn
      (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ hx => hst hx)) hr.1.le
  · rintro s t ⟨a, C, ha, hC, hs⟩ ⟨b, B, hb, hB, ht⟩
    refine ⟨min a b, C + B, lt_min ha hb, add_nonneg hC hB, fun r hr w hw => ?_⟩
    have hu := integral_mono_measure (Measure.restrict_union_le (μ := surfaceMeasure Ω) s t)
      (f := fun x => w x ^ 2) (.of_forall fun _ => sq_nonneg _)
      (Integrable.add_measure (hint w hw).integrableOn (hint w hw).integrableOn)
    rw [integral_add_measure (hint w hw).integrableOn (hint w hw).integrableOn] at hu
    apply (mul_le_mul_of_nonneg_left hu hr.1.le).trans
    rw [mul_add, add_mul]
    exact add_le_add (hs r ⟨hr.1, (le_min_iff.mp hr.2).1⟩ w hw)
      (ht r ⟨hr.1, (le_min_iff.mp hr.2).2⟩ w hw)
  · intro p hp
    obtain ⟨P, hP, D, R, a, H⟩ := patch_at h p hp
    exact ⟨P, hP, on_patch H h⟩

/-- On a smooth bounded domain there are constants `a > 0` and `C ≥ 0` such that each
ambient smooth function satisfies `r ‖w‖²_{∂Ω} ≤ C (‖w‖²_Ω + r² ‖∇w‖²_Ω)` in the indicated
`L²` norms for every `0 < r ≤ a`. -/
public theorem trace_bound (h : IsSmoothBoundedDomain Ω) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ r ∈ Ioc 0 a, ∀ w : E n → ℝ, ContDiff ℝ ∞ w →
      r * (∫ x, w x ^ 2 ∂surfaceMeasure Ω) ≤ C * ((∫ x in Ω, w x ^ 2) +
        r ^ 2 * ∫ x in Ω, ∑ i, partialDeriv i w x ^ 2) := by
  have : IsFiniteMeasure (surfaceMeasure Ω) := (surface_bound h).1
  have he : (surfaceMeasure Ω).restrict (frontier Ω) = surfaceMeasure Ω := by
    rw [surfaceMeasure, Measure.restrict_smul, Measure.restrict_restrict_of_subset Subset.rfl]
  simpa only [Estimate, he, energy] using on_frontier h

end

end Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization
