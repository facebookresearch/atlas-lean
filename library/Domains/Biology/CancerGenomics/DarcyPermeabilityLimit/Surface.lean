/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain
import MathlibExt.Analysis.PDE.WeakMollification
import MathlibExt.MeasureTheory.Measure.HausdorffEuclidean
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Surface growth and inward translations

For the bounded three-dimensional domains in the weak formulation, use a local defining
function whose increment along the chart normal equals the displacement. On each patch this
gives a Lipschitz parametrization of the frontier. The Lipschitz domain cover supplies inward cones.
Projection is contractive even for balls centered off the boundary. A finite cover then gives
a uniform quadratic upper bound for the normalized surface measure.
-/

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open MathlibExt.Analysis.PDE.WeakMollification (finite_cone_cover)
open MeasureTheory Set Topology Filter Metric Module
open scoped ENNReal NNReal RealInnerProductSpace

namespace Domains.Biology.CancerGenomics.DarcyPermeabilityLimit

variable {Ω : Set (E 3)} {x y : E 3}

private structure Patch (Ω : Set (E 3)) (x : E 3) where
  r : ℝ
  hr : 0 < r
  ν : E 3
  unit : ‖ν‖ = 1
  F : E 3 → ℝ
  K : ℝ≥0
  lip : LipschitzOnWith K F (ball x r)
  shift : ∀ z : E 3, ∀ t : ℝ, F (z + t • ν) = F z + t
  inside : ∀ z ∈ ball x r, z ∈ Ω ↔ F z < 0

private theorem exists_patch (hΩ : HasBoundaryOfClass 3 Ω) (hx : x ∈ frontier Ω) :
    Nonempty (Patch Ω x) := by
  obtain ⟨R, hR, ν, hν, g, hg, hinv, hgraph⟩ := hΩ.2 x hx
  let F := fun z => ⟪z, ν⟫ - g z
  have hd : ContDiffAt ℝ 1 F x := by
    have hg' : ContDiffAt ℝ 1 g x := (hg.contDiffAt (ball_mem_nhds x hR)).of_le (by norm_num)
    exact (contDiffAt_id.inner ℝ contDiffAt_const).sub hg'
  obtain ⟨K, s, hs, hl⟩ := hd.exists_lipschitzOnWith
  obtain ⟨r, hr, he⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (ball_mem_nhds x hR))
  refine ⟨⟨r, hr, ν, hν, F, K, hl.mono (he.trans inter_subset_left), ?_, ?_⟩⟩
  · intro z t
    simp only [F, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, hinv]
    ring
  · intro z hz
    have hzR := (he hz).2
    have e := Set.ext_iff.mp hgraph z
    simpa only [mem_inter_iff, mem_ofPred_eq, hzR, and_true, true_and, F, sub_neg] using e

private theorem Patch.on_closure (c : Patch Ω x) (hy : y ∈ closure Ω) (hb : y ∈ ball x c.r) :
    c.F y ≤ 0 := by
  by_contra! h
  have hc : ContinuousAt c.F y := c.lip.continuousOn.continuousAt (isOpen_ball.mem_nhds hb)
  have hpos : ∀ᶠ z in 𝓝 y, 0 < c.F z := hc.eventually (lt_mem_nhds h)
  obtain ⟨z, hz, hz', he⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
    (hpos.and (isOpen_ball.mem_nhds hb))).exists
  exact (c.inside z he).mp hz |>.not_ge hz'.le

private theorem Patch.parametrize (c : Patch Ω x) (ho : IsOpen Ω) :
    ∃ (p : E 3 → E 2) (f : E 2 → E 3), p x = 0 ∧ LipschitzWith 1 p ∧
      LipschitzOnWith (1 + c.K) f (ball 0 c.r) ∧
      ∀ z ∈ frontier Ω ∩ ball x c.r, f (p z) = z := by
  have : Fact (finrank ℝ (E 3) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hn : c.ν ≠ 0 := norm_ne_zero_iff.mp (c.unit.trans_ne one_ne_zero)
  let V := (ℝ ∙ c.ν)ᗮ
  let e : V ≃ₗᵢ[ℝ] E 2 := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 hn).repr
  let p := fun z => e (V.orthogonalProjectionOnto (z - x))
  let q := fun u : E 2 => x + (e.symm u : E 3)
  have hq (u v : E 2) : dist (q u) (q v) = dist u v := by
    rw [show dist (q u) (q v) = dist (e.symm u) (e.symm v) from
      dist_add_left x (e.symm u : E 3) (e.symm v : E 3)]
    exact e.symm.isometry.dist_eq _ _
  have hball (u : E 2) (hu : u ∈ ball 0 c.r) : q u ∈ ball x c.r := by
    have h0 : q 0 = x := by simp [q]
    exact mem_ball.mpr ((show dist (q u) x = dist u 0 by rw [← h0, hq]).trans_lt hu)
  refine ⟨p, fun u => q u - c.F (q u) • c.ν, by simp [p], ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun u v => ?_
    dsimp only [p]
    rw [e.isometry.dist_eq]
    simpa only [dist_sub_right] using
      V.lipschitzWith_orthogonalProjectionOnto.dist_le_mul (u - x) (v - x)
  · refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    refine (dist_sub_sub_le _ _ _ _).trans ?_
    have hl := c.lip.dist_le_mul _ (hball u hu) _ (hball v hv)
    rw [Real.dist_eq, hq] at hl
    rw [hq, dist_eq_norm (c.F (q u) • c.ν), ← sub_smul, norm_smul, c.unit, mul_one,
      Real.norm_eq_abs, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
    exact add_le_add le_rfl hl
  · intro z hz
    have he : c.F z = 0 := le_antisymm (c.on_closure (frontier_subset_closure hz.1) hz.2)
      (not_lt.mp fun h => (show z ∈ closure Ω \ Ω from ho.frontier_eq ▸ hz.1).2
        ((c.inside z hz.2).mpr h))
    have hperp := Submodule.sub_starProjection_mem_orthogonal (K := V) (z - x)
    change z - x - V.starProjection (z - x) ∈ (ℝ ∙ c.ν)ᗮᗮ at hperp
    rw [Submodule.orthogonal_orthogonal] at hperp
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hperp
    have hdecomp : q (p z) + t • c.ν = z := by
      dsimp only [q, p]
      rw [e.symm_apply_apply, Submodule.coe_orthogonalProjectionOnto_apply, ht]
      abel
    have hshift := c.shift (q (p z)) t
    rw [hdecomp, he] at hshift
    change q (p z) - c.F (q (p z)) • c.ν = z
    rw [show c.F (q (p z)) = -t by linarith, neg_smul, sub_neg_eq_add, hdecomp]

private theorem Patch.growth (c : Patch Ω x) (ho : IsOpen Ω) (z : E 3) {h : ℝ} (hh : 0 < h) :
    Measure.hausdorffMeasure (2 : ℝ) (ball z h ∩ (frontier Ω ∩ ball x c.r)) ≤
      ((↑(1 + c.K) : ℝ≥0∞) ^ 2 * 2 ^ 2) * ENNReal.ofReal h ^ 2 := by
  obtain ⟨p, f, hp, hl, hf, he⟩ := c.parametrize ho
  let s := ball (p z) h ∩ ball 0 c.r
  have map_ball {a b : E 3} {r : ℝ} (ha : a ∈ ball b r) : p a ∈ ball (p b) r := by
    have hd := hl.dist_le_mul a b
    rw [NNReal.coe_one, one_mul] at hd
    exact mem_ball.mpr (hd.trans_lt ha)
  have hsub : ball z h ∩ (frontier Ω ∩ ball x c.r) ⊆ f '' s := by
    rintro y ⟨hy, hy'⟩
    exact ⟨p y, ⟨map_ball hy, hp ▸ map_ball hy'.2⟩, he _ hy'⟩
  refine (measure_mono hsub).trans ?_
  refine ((hf.mono (show s ⊆ ball 0 c.r from inter_subset_right)).hausdorffMeasure_image_le
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  refine (mul_le_mul_right (measure_mono (show s ⊆ ball (p z) h from inter_subset_left)) _).trans ?_
  have h₂ : Measure.hausdorffMeasure (2 : ℝ) (ball (p z) h) = ENNReal.ofReal (2 * h) ^ 2 := by
    simpa only [Nat.cast_ofNat] using MathlibExt.EuclideanSpace.hausdorffMeasure_ball (p z) hh
  rw [h₂, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_pow,
    ENNReal.rpow_two, mul_assoc]

private theorem frontier_growth (hΩ : IsBoundedC3Domain Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z : E 3, ∀ h : ℝ, 0 < h →
      Measure.hausdorffMeasure (2 : ℝ) (ball z h ∩ frontier Ω) ≤ C * ENNReal.ofReal h ^ 2 := by
  classical
  let c (i : frontier Ω) := Classical.choice (exists_patch hΩ.2.2 i.property)
  let U (i : frontier Ω) := ball i.val (c i).r
  have cover : frontier Ω ⊆ ⋃ i, U i := fun y hy =>
    mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (c ⟨y, hy⟩).hr⟩
  have hc := hΩ.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U (fun _ => isOpen_ball) cover
  let A (i : frontier Ω) := (↑(1 + (c i).K) : ℝ≥0∞) ^ 2 * 2 ^ 2
  refine ⟨∑ i ∈ s, A i, ENNReal.sum_ne_top.mpr ?_, fun z h hh => ?_⟩
  · exact fun _ _ => ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  · let V (i : frontier Ω) := ball z h ∩ (frontier Ω ∩ U i)
    have hsub : ball z h ∩ frontier Ω ⊆ ⋃ i ∈ s, V i := by
      rintro y ⟨hy, hf⟩
      obtain ⟨i, hi, he⟩ := mem_iUnion₂.mp (hs hf)
      exact mem_iUnion₂.mpr ⟨i, hi, hy, hf, he⟩
    rw [Finset.sum_mul]
    exact (measure_mono hsub).trans ((measure_biUnion_finset_le s V).trans
      (Finset.sum_le_sum fun i _ => (c i).growth hΩ.2.2.1 z hh))

/-- On a bounded domain in three dimensions with `C³` boundary, the normalized surface measure
of every open ball of positive radius is bounded by a common finite constant times the square
of its radius. The center is arbitrary. -/
public theorem surfaceMeasure_ball_le (hΩ : IsBoundedC3Domain Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z : E 3, ∀ h : ℝ, 0 < h →
      surfaceMeasure Ω (ball z h) ≤ C * ENNReal.ofReal h ^ 2 := by
  obtain ⟨C, hC, h⟩ := frontier_growth hΩ
  let a := volume (ball (0 : E 2) 1) / (2 : ℝ≥0∞) ^ 2
  have ha : a ≠ ⊤ := ENNReal.div_ne_top measure_ball_lt_top.ne (by positivity)
  refine ⟨a * C, ENNReal.mul_ne_top ha hC, fun z r hr => ?_⟩
  rw [surfaceMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball,
    mul_assoc]
  exact mul_le_mul_right (h z r hr) a

/-- The normalized surface measure of a bounded three-dimensional domain with `C³` boundary
is finite. -/
public theorem finite_surfaceMeasure (hΩ : IsBoundedC3Domain Ω) :
    IsFiniteMeasure (surfaceMeasure Ω) := by
  obtain ⟨C, hC, h⟩ := surfaceMeasure_ball_le hΩ
  obtain ⟨r, hr, he⟩ := hΩ.2.1.closure.subset_ball_lt 0 0
  have eq : surfaceMeasure Ω univ = surfaceMeasure Ω (ball 0 r) := by
    rw [surfaceMeasure, smul_apply, smul_apply, Measure.restrict_apply_univ,
      Measure.restrict_apply measurableSet_ball, inter_eq_self_of_subset_right
        (frontier_subset_closure.trans he)]
  exact ⟨eq.trans_lt ((h 0 r hr).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))))⟩

/-- A bounded three-dimensional domain with `C³` boundary is a bounded Lipschitz domain. -/
public theorem lipschitz_domain (hΩ : IsBoundedC3Domain Ω) : IsBoundedLipschitzDomain Ω := by
  refine ⟨hΩ.2.2.1, hΩ.2.1, ?_⟩
  intro b hb
  obtain ⟨R, hR, ν, hν, f, hf, hinv, hgraph⟩ := hΩ.2.2.2 b hb
  have hs : ContDiffAt ℝ 1 f b := (hf.contDiffAt (ball_mem_nhds b hR)).of_le (by norm_num)
  obtain ⟨K, U, hU, hK⟩ := hs.exists_lipschitzOnWith
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (ball_mem_nhds b hR))
  obtain ⟨F, hF, he⟩ := hK.extend_real
  let V := (ℝ ∙ ν)ᗮ
  let q := fun y => b + V.starProjection (y - b)
  have hq : LipschitzWith 1 q := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    dsimp only [q]
    rw [dist_add_left]
    simpa only [dist_sub_right] using
      V.lipschitzWith_starProjection.dist_le_mul (y - b) (z - b)
  refine ⟨r, hr, -ν, by rw [norm_neg, hν], K, fun y => -F (q y), ?_, ?_, ?_⟩
  · have h := (hF.comp hq).neg
    rw [mul_one] at h
    exact h
  · intro y s
    have hn : V.starProjection ν = 0 :=
      Submodule.starProjection_orthogonalComplement_singleton_eq_zero ν
    dsimp only [q]
    rw [add_sub_right_comm, map_add, map_smul, map_neg, hn, neg_zero, smul_zero, add_zero]
  · ext y
    by_cases hy : y ∈ ball b r
    · have hyr := (hsub hy).2
      have hby : q y ∈ U := by
        have e : q b = b := by simp [q]
        have hd := hq.dist_le_mul y b
        rw [e, NNReal.coe_one, one_mul] at hd
        exact (hsub (mem_ball.mpr (hd.trans_lt hy))).1
      have hm := Submodule.sub_starProjection_mem_orthogonal (K := V) (y - b)
      change y - b - V.starProjection (y - b) ∈ (ℝ ∙ ν)ᗮᗮ at hm
      rw [Submodule.orthogonal_orthogonal] at hm
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hm
      have hqf : F (q y) = f y := by
        rw [← he hby, ← hinv (q y) s, hs]
        congr 1
        dsimp only [q]
        abel
      simpa only [mem_inter_iff, mem_ofPred_eq, hy, hyr, and_true, true_and, hqf,
        inner_neg_right, neg_lt_neg_iff] using Set.ext_iff.mp hgraph y
    · simp only [mem_inter_iff, mem_ofPred_eq, hy, and_false, false_and]

/-- The closure of a bounded three-dimensional domain with `C³` boundary admits a finite
cover by open balls. On the intersection of each doubled ball with the closure, all directions
in some open ball give displacements into the domain at every scale in `(0, 1]`. -/
public theorem exists_inward_cover (hΩ : IsBoundedC3Domain Ω) :
    ∃ (s : Finset (closure Ω)) (r : closure Ω → ℝ), (∀ i, 0 < r i) ∧
      (closure Ω ⊆ ⋃ i ∈ s, ball i.val (r i)) ∧
      ∀ i ∈ s, ∃ a : E 3, ∃ δ > 0, ∀ y ∈ closure Ω ∩ ball i.val (2 * r i),
        ∀ v ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, y + t • v ∈ Ω := by
  obtain ⟨I, ρ, a, δ, hcov, hc⟩ := finite_cone_cover (lipschitz_domain hΩ)
  have patch (i : closure Ω) : ∃ R > 0, ∃ v : E 3, ∃ ε > 0, ∀ y ∈ closure Ω ∩ ball i.val R,
      ∀ w ∈ ball v ε, ∀ t ∈ Ioc (0 : ℝ) 1, y + t • w ∈ Ω := by
    obtain ⟨j, hj, hi⟩ := mem_iUnion₂.mp (hcov i.property)
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball i.val hi
    exact ⟨R, hR, a j, δ j, (hc j hj).2.1,
      fun y hy => (hc j hj).2.2 y ⟨hy.1, hsub hy.2⟩⟩
  choose R hR h using patch
  let r (i : closure Ω) := R i / 2
  have hr (i : closure Ω) : 0 < r i := half_pos (hR i)
  have cover : closure Ω ⊆ ⋃ i : closure Ω, ball i.val (r i) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr _)⟩
  obtain ⟨s, hs⟩ := hΩ.2.1.isCompact_closure.elim_finite_subcover _ (fun _ => isOpen_ball) cover
  refine ⟨s, r, hr, hs, fun i _ => ?_⟩
  rw [show 2 * r i = R i from mul_div_cancel₀ _ two_ne_zero]
  exact h i

end Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
