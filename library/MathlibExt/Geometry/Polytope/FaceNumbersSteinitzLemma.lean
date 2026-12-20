/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Polytope.BoundaryComplex
public import MathlibExt.Geometry.Polytope.EulerPoincare
public import MathlibExt.Combinatorics.CyclicPolytopeFaceCount
import MathlibExt.Geometry.Polytope.Balinski
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import MathlibExt.Analysis.InnerProductSpace.PolarSet

/-!
# Steinitz's lemma for three-dimensional polytopes

`MathlibExt.Geometry.Polytope.FaceNumbersWanted.steinitz_lemma` characterizes the f-vectors of
three-dimensional polytopes. The inequalities follow from Euler's equation, the degree bound
and polarity. The converse uses convex hulls of two parallel polygonal layers and their polars.

Source: G. M. Ziegler, "Convex polytopes: extremal constructions and f-vector shapes",
IAS/Park City Math. Ser. 14 (2004), Lemma 1.1, arXiv:math/0411400v2.
-/

@[expose] public section

open Set
open MathlibExt.Geometry.Polytope
open MathlibExt.Combinatorics.UpperBoundSimplicialSpheresWanted.Combinatorics
open UpperBoundSimplicialSpheresProblem (cyclicPolytopeFaceCount)
open scoped Sym2

namespace MathlibExt.Geometry.Polytope.FaceNumbersWanted

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private abbrev hull (s : Finset Space) := convexHull ℝ (s : Set Space)

private noncomputable abbrev faceDim (F : Set Space) :=
  Module.finrank ℝ (affineSpan ℝ F).direction

private abbrev facesOfDim (s : Finset Space) (k : ℕ) : Set (Set Space) :=
  {F | F ∈ faces s ∧ F.Nonempty ∧ faceDim F = k}

private theorem facesOfDim_finite (s : Finset Space) (k : ℕ) : (facesOfDim s k).Finite :=
  (faces_finite s).subset fun _ h => h.1

private theorem face_span_eq {s : Finset Space} {F : Set Space} (hF : F ∈ faces s) :
    hull s ∩ (affineSpan ℝ F : Set Space) = F := by
  rcases F.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨l, hl⟩ := hF hn
  obtain ⟨x, hx⟩ := hn
  have he : ∀ y ∈ F, l y = l x := by
    intro y hy
    rw [hl] at hy
    have hx' := hx
    rw [hl] at hx'
    exact (hx'.2 _ hy.1).antisymm (hy.2 _ hx'.1)
  have hspan : affineSpan ℝ F ≤ AffineSubspace.mk' x l.toLinearMap.ker := by
    apply affineSpan_le.mpr
    intro y hy
    change y ∈ AffineSubspace.mk' x l.toLinearMap.ker
    rw [AffineSubspace.mem_mk']
    change l (y - x) = 0
    rw [map_sub, he y hy, sub_self]
  refine Subset.antisymm ?_ ?_
  swap
  · intro y hy
    exact ⟨hF.subset hy, mem_affineSpan ℝ hy⟩
  rintro y ⟨hy, hyspan⟩
  have h := hspan hyspan
  rw [AffineSubspace.mem_mk'] at h
  change l (y - x) = 0 at h
  rw [map_sub, sub_eq_zero] at h
  rw [hl] at hx ⊢
  exact ⟨hy, fun z hz => h ▸ hx.2 z hz⟩

private theorem full_dim {s : Finset Space} (hs : (interior (hull s)).Nonempty) :
    dim s = 3 := by
  have h := (convex_convexHull ℝ (s : Set Space)).interior_nonempty_iff_affineSpan_eq_top.mp hs
  unfold dim
  rw [h, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace, Fintype.card_fin]

private theorem euler_three {s : Finset Space} (hs : (interior (hull s)).Nonempty) :
    (faceNumber s 0 : ℤ) - faceNumber s 1 + faceNumber s 2 = 2 := by
  have hne : s.Nonempty := by
    simpa only [Finset.coe_nonempty, convexHull_nonempty_iff] using
      (hs.mono interior_subset : (hull s).Nonempty)
  have hd := full_dim hs
  have hset : facesOfDim s 3 = {hull s} := by
    ext F
    constructor
    · rintro ⟨hF, hn, hdim⟩
      have hdir : (affineSpan ℝ F).direction = ⊤ := by
        apply Submodule.eq_of_le_of_finrank_eq le_top
        simpa [finrank_euclideanSpace] using hdim
      have hspan : affineSpan ℝ F = ⊤ := (AffineSubspace.direction_eq_top_iff_of_nonempty
        (hn.mono (subset_affineSpan ℝ F))).mp hdir
      simpa [hspan] using (face_span_eq hF).symm
    · rintro (rfl : F = hull s)
      exact ⟨IsExposed.refl _, hne.to_set.convexHull, hd⟩
  have htop : faceNumber s 3 = 1 := by
    change (facesOfDim s 3).ncard = 1
    rw [hset, ncard_singleton]
  have h := euler_poincare s hne
  rw [hd] at h
  norm_num [Finset.sum_range_succ, htop] at h
  linarith

private theorem extreme_iff_singleton_face {s : Finset Space} {x : Space} :
    x ∈ (hull s).extremePoints ℝ ↔ ({x} : Set Space) ∈ faces s := by
  refine ⟨fun hx => ?_, fun hx => (IsExposed.isExtreme hx).mem_extremePoints⟩
  have hxs : x ∈ (s : Set Space) := extremePoints_convexHull_subset hx
  have hout : x ∉ convexHull ℝ ((s : Set Space) \ {x}) := by
    intro h
    exact ((convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hx).2
      (convexHull_mono (sdiff_subset_sdiff_left (subset_convexHull ℝ _)) h)
  obtain ⟨l, c, hlt, hcx⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (s.finite_toSet.sdiff.isCompact_convexHull ℝ).isClosed hout
  have hxy (y : Space) (hy : y ∈ s) (hyx : y ≠ x) : l y < l x :=
    (hlt y (subset_convexHull ℝ _ ⟨hy, hyx⟩)).trans hcx
  have he := isExposed_convexHull_of_forall_le s {x} l (l x)
    (fun y hy => by
      rcases eq_or_ne y x with rfl | hne
      · exact le_rfl
      · exact (hxy y hy hne).le)
    (fun y hy => by rcases mem_singleton_iff.mp hy with rfl; exact ⟨hxs, rfl⟩)
    (fun y hy heq => mem_singleton_iff.mpr (by
      by_contra hn
      exact (hxy y hy hn).ne heq))
  simpa [faces] using he

private theorem vertices_eq_faceNumber (s : Finset Space) :
    ((hull s).extremePoints ℝ).ncard = faceNumber s 0 := by
  apply Set.BijOn.ncard_eq (f := fun x => {x})
  refine ⟨?_, fun _ _ _ _ h => singleton_injective h, ?_⟩
  · intro x hx
    exact ⟨extreme_iff_singleton_face.mp hx, singleton_nonempty _, by simp⟩
  · rintro F ⟨hF, ⟨x, hx⟩, hz⟩
    have hbot : (affineSpan ℝ F).direction = ⊥ :=
      Submodule.eq_of_le_of_finrank_eq bot_le (by simpa using hz.symm) |>.symm
    have he : F = {x} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr hx)
      intro y hy
      have h := vsub_mem_vectorSpan ℝ hy hx
      rw [← direction_affineSpan, hbot, Submodule.mem_bot] at h
      exact mem_singleton_iff.mpr (vsub_eq_zero_iff_eq.mp h)
    exact ⟨x, extreme_iff_singleton_face.mpr (he ▸ hF), he.symm⟩

private theorem connected_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsVertexConnected k) (v : V) :
    k ≤ G.degree v := by
  classical
  by_contra! hdeg
  let S := G.neighborFinset v
  have hS : S.card < k := (G.card_neighborFinset_eq_degree v).trans_lt hdeg
  have hv : v ∉ S := by simp [S]
  have hcard : S.card < (Finset.univ.erase v : Finset V).card := by
    simp only [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have := hG.card_gt
    omega
  obtain ⟨w, hw, hwS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  let v' : ↥((S : Set V)ᶜ) := ⟨v, hv⟩
  let w' : ↥((S : Set V)ᶜ) := ⟨w, hwS⟩
  let : Nontrivial ↥((S : Set V)ᶜ) :=
    ⟨v', w', fun he => (Finset.ne_of_mem_erase hw) (congrArg Subtype.val he).symm⟩
  have hconn := hG.connected_induce_compl S hS
  obtain ⟨u, hu⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr
    (hconn.preconnected.not_isIsolated v')
  exact u.property ((G.mem_neighborFinset _ _).mpr (SimpleGraph.induce_adj.mp hu))

private theorem edges_le_faceNumber (s : Finset Space) :
    (graph s).edgeSet.ncard ≤ faceNumber s 1 := by
  classical
  let V := (hull s).extremePoints ℝ
  let G := graph s
  let f (e : Sym2 V) : Set Space :=
    convexHull ℝ (((e.map Subtype.val).toFinset : Finset Space) : Set Space)
  have f_pair (u v : V) : f s(u, v) = segment ℝ (u : Space) v := by
    simp [f, Sym2.toFinset_mk_eq, convexHull_pair]
  have hmem : MapsTo f G.edgeSet (facesOfDim s 1) := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro he
      have ha : G.Adj u v := (SimpleGraph.mem_edgeSet G).mp he
      rw [f_pair]
      refine ⟨ha.2, ⟨_, left_mem_segment ℝ _ _⟩, ?_⟩
      unfold faceDim
      rw [← convexHull_pair, affineSpan_convexHull, direction_affineSpan, vectorSpan_pair]
      exact finrank_span_singleton (sub_ne_zero.mpr (fun h => ha.1 (Subtype.ext h)))
  have ends (u v : V) : f s(u, v) ∩ V = {(u : Space), (v : Space)} := by
    rw [f_pair, ← convexHull_pair]
    refine Subset.antisymm ?_ (fun x hx => ⟨subset_convexHull ℝ _ hx, ?_⟩)
    · intro x hx
      exact extremePoints_convexHull_subset
        (inter_extremePoints_subset_extremePoints_of_subset
          (convexHull_min (pair_subset u.property.1 v.property.1)
            (convex_convexHull ℝ (s : Set Space))) hx)
    · rcases mem_insert_iff.mp hx with rfl | hx
      · exact u.property
      · exact mem_singleton_iff.mp hx ▸ v.property
  have hinj : Function.Injective f := by
    intro e e'
    induction e, e' using Sym2.inductionOn₂ with
    | _ a b c d =>
      intro he
      have hp : ({(a : Space), (b : Space)} : Set Space) = {(c : Space), (d : Space)} := by
        rw [← ends, ← ends, he]
      have h := Set.pair_eq_pair_iff.mp hp
      exact Sym2.eq_iff.mpr (h.imp (fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
        (fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩))
  exact Set.ncard_le_ncard_of_injOn f hmem hinj.injOn (facesOfDim_finite s 1)

private theorem vertices_bound {s : Finset Space} (hs : (interior (hull s)).Nonempty) :
    (faceNumber s 0 : ℤ) ≤ 2 * faceNumber s 2 - 4 := by
  classical
  let V := (hull s).extremePoints ℝ
  let : Fintype V := (extremePoints_finite s).fintype
  have hne : s.Nonempty := by
    simpa only [Finset.coe_nonempty, convexHull_nonempty_iff] using
      (hs.mono interior_subset : (hull s).Nonempty)
  have hg := MathlibExt.Geometry.Polytope.GraphWanted.balinski s hne (full_dim hs)
  let G := graph s
  let : DecidableRel G.Adj := Classical.decRel _
  have hdeg (v : V) : 3 ≤ G.degree v := connected_degree hg v
  have hsum : 3 * Fintype.card V ≤ 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simpa [mul_comm] using Finset.sum_le_sum (s := (Finset.univ : Finset V))
      (fun v _ => hdeg v)
  have hv : Fintype.card V = faceNumber s 0 := by
    rw [← vertices_eq_faceNumber]
    exact Set.fintypeCard_eq_ncard V
  have he : G.edgeFinset.card ≤ faceNumber s 1 := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    exact edges_le_faceNumber s
  have hm : 3 * faceNumber s 0 ≤ 2 * faceNumber s 1 := by
    rw [← hv]
    exact hsum.trans (Nat.mul_le_mul_left 2 he)
  have hm' : (3 : ℤ) * faceNumber s 0 ≤ 2 * faceNumber s 1 := by exact_mod_cast hm
  linarith [euler_three hs]

open Filter
open scoped Topology

-- At a vertex, the active constraints leave no nonzero direction of motion.
private def halfspaces {ι : Type*} (l : ι → StrongDual ℝ Space) (b : ι → ℝ) : Set Space :=
  {x | ∀ i, l i x ≤ b i}

private theorem halfspaces_convex {ι : Type*} (l : ι → StrongDual ℝ Space) (b : ι → ℝ) :
    Convex ℝ (halfspaces l b) := by
  have h : halfspaces l b = ⋂ i, {w | l i w ≤ b i} := by ext; simp [halfspaces]
  rw [h]
  exact convex_iInter fun i => convex_halfSpace_le (l i).toLinearMap.isLinear (b i)

private theorem halfspaces_closed {ι : Type*} (l : ι → StrongDual ℝ Space) (b : ι → ℝ) :
    IsClosed (halfspaces l b) := by
  have h : halfspaces l b = ⋂ i, {w | l i w ≤ b i} := by ext; simp [halfspaces]
  rw [h]
  exact isClosed_iInter fun i => isClosed_le (l i).continuous continuous_const

private theorem halfspaces_mem_interior {ι : Type*} [Finite ι]
    {l : ι → StrongDual ℝ Space} {b : ι → ℝ} {x : Space} (hx : ∀ i, l i x < b i) :
    x ∈ interior (halfspaces l b) := by
  let U := ⋂ i, {y | l i y < b i}
  have hopen : IsOpen U :=
    isOpen_iInter_of_finite fun i => isOpen_lt (l i).continuous continuous_const
  have hU : U ⊆ halfspaces l b :=
    fun _ hy i => le_of_lt (mem_iInter.mp hy i)
  exact interior_maximal hU hopen (mem_iInter.mpr hx)

private theorem extreme_halfspaces {ι : Type*} [Finite ι]
    {l : ι → StrongDual ℝ Space} {b : ι → ℝ} {x : Space} :
    x ∈ (halfspaces l b).extremePoints ℝ ↔
      x ∈ halfspaces l b ∧ (∀ v, (∀ i, l i x = b i → l i v = 0) → v = 0) := by
  classical
  rw [mem_extremePoints_iff_left]
  constructor
  · intro ⟨hx, he⟩
    refine ⟨hx, fun v hv => ?_⟩
    have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        ∀ i, l i (x - t • v) ≤ b i ∧ l i (x + t • v) ≤ b i := by
      apply Filter.eventually_all.mpr
      intro i
      by_cases hi : l i x = b i
      · exact Eventually.of_forall (fun t => by simp [map_smul, hv i hi, hi])
      · have hlt : l i x < b i := (hx i).lt_of_ne hi
        have hsub : Continuous (fun t : ℝ => l i (x - t • v)) := by fun_prop
        have hadd : Continuous (fun t : ℝ => l i (x + t • v)) := by fun_prop
        have hm : l i (x - (0 : ℝ) • v) < b i := by simpa using hlt
        have hp : l i (x + (0 : ℝ) • v) < b i := by simpa using hlt
        exact ((hsub.continuousAt.eventually_lt continuousAt_const hm).and
          (hadd.continuousAt.eventually_lt continuousAt_const hp)).mono
          (fun _ h => ⟨h.1.le, h.2.le⟩)
    have ht : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, hh, hpos⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and ht).exists
    have h := he (x - t • v) (fun i => (hh i).1) (x + t • v) (fun i => (hh i).2)
      (mem_openSegment_sub_add x (t • v))
    have hz : t • v = 0 := by simpa using (sub_eq_self.mp h)
    exact (smul_eq_zero.mp hz).resolve_left hpos.ne'
  · rintro ⟨hx, he⟩
    refine ⟨hx, ?_⟩
    rintro y hy z hz ⟨a, c, ha, hc, hac, rfl⟩
    have hzero : y - (a • y + c • z) = 0 := by
      apply he
      intro i hi
      rw [map_sub, hi]
      have heq := hi
      simp only [map_add, map_smul, smul_eq_mul] at heq
      have h₁ := mul_le_mul_of_nonneg_left (hz i) hc.le
      have h₂ : a * l i y = a * b i := by
        apply le_antisymm (mul_le_mul_of_nonneg_left (hy i) ha.le)
        nlinarith only [heq, h₁, congrArg (fun t : ℝ => t * b i) hac]
      exact sub_eq_zero.mpr (mul_left_cancel₀ ha.ne' h₂)
    exact sub_eq_zero.mp hzero

private theorem halfspaces_polytope {ι : Type*} [Finite ι]
    (l : ι → StrongDual ℝ Space) (b : ι → ℝ) (hk : IsCompact (halfspaces l b)) :
    ∃ s : Finset Space, hull s = halfspaces l b := by
  classical
  let V := (halfspaces l b).extremePoints ℝ
  let active (x : Space) : Set ι := {i | l i x = b i}
  have hinj : InjOn active V := by
    intro x hx y hy he
    apply sub_eq_zero.mp
    apply (extreme_halfspaces.mp hx).2 (x - y)
    intro i hi
    have hj : i ∈ active y := he ▸ (hi : i ∈ active x)
    change l i y = b i at hj
    rw [map_sub, hi, hj, sub_self]
  have hfin : V.Finite := (finite_univ (α := Set ι)).of_injOn (mapsTo_univ _ _) hinj
  refine ⟨hfin.toFinset, ?_⟩
  change convexHull ℝ (↑hfin.toFinset : Set Space) = halfspaces l b
  rw [Finite.coe_toFinset, ← (hfin.isCompact_convexHull ℝ).isClosed.closure_eq]
  exact closure_convexHull_extremePoints hk (halfspaces_convex l b)


open MetaMathlibExt (polarSet)
open InnerProductSpace

private theorem polar_hull (s : Finset Space) :
    polarSet (hull s) = halfspaces (fun x : ↥(s : Set Space) => innerSL ℝ (x : Space))
      (fun _ => 1) := by
  ext y
  constructor
  · intro hy x
    exact hy x (subset_convexHull ℝ _ x.property)
  · intro hy x hx
    have h : innerSL ℝ y x ≤ 1 := convexHull_min (t := {z | innerSL ℝ y z ≤ 1})
      (fun z hz => by
        change innerSL ℝ y z ≤ 1
        simpa only [innerSL_apply_apply, real_inner_comm y z] using
          (hy ⟨z, hz⟩ : inner ℝ z y ≤ 1))
      (convex_halfSpace_le (innerSL ℝ y).toLinearMap.isLinear 1) hx
    simpa only [innerSL_apply_apply, real_inner_comm y x] using h

private theorem polar_compact {s : Finset Space} (h : (0 : Space) ∈ interior (hull s)) :
    IsCompact (polarSet (hull s)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have hbound : polarSet (hull s) ⊆ Metric.closedBall (0 : Space) (2 / r) := by
    intro y hy
    rw [mem_closedBall_iff_norm, sub_zero]
    by_cases hy0 : y = 0
    · simpa [hy0] using div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr.le
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let t := r / (2 * ‖y‖)
    have ht : 0 < t := by dsimp [t]; positivity
    have htm : t * (2 * ‖y‖) = r := div_mul_cancel₀ _ (by positivity)
    have hmem : t • y ∈ hull s := hball (by
      rw [mem_ball_iff_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      linarith)
    have hineq := hy (t • y) hmem
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hineq
    apply (le_div_iff₀ hr).mpr
    nlinarith only [hineq, congrArg (· * ‖y‖) htm]
  rw [polar_hull] at hbound ⊢
  exact (isCompact_closedBall _ _).of_isClosed_subset (halfspaces_closed _ _) hbound

private theorem polar_bipolar {s : Finset Space} (h : (0 : Space) ∈ hull s) :
    polarSet (polarSet (hull s)) = hull s := by
  refine Subset.antisymm ?_ (fun x hx y hy => by
    simpa only [real_inner_comm y x] using (hy x hx : inner ℝ x y ≤ 1))
  intro x hx
  by_contra hout
  obtain ⟨l, c, hc, hcx⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (s.finite_toSet.isCompact_convexHull ℝ).isClosed hout
  have hcpos : 0 < c := by simpa using hc 0 h
  let y := c⁻¹ • (toDual ℝ Space).symm l
  have hval (z : Space) : inner ℝ y z = l z / c := by
    simp [y, real_inner_smul_left, toDual_symm_apply, div_eq_mul_inv, mul_comm]
  have hy : y ∈ polarSet (hull s) := by
    intro z hz
    rw [real_inner_comm y z, hval, div_le_iff₀ hcpos, one_mul]
    exact (hc z hz).le
  have hle := hx y hy
  rw [hval, div_le_iff₀ hcpos, one_mul] at hle
  exact hcx.not_ge hle

-- Polarity identifies a facet by its normalized supporting functional.
private def supportingSlice (s : Finset Space) (y : Space) : Set Space :=
  {x ∈ hull s | inner ℝ y x = 1}

private theorem supportingSlice_face {s : Finset Space} {y : Space}
    (hy : y ∈ polarSet (hull s)) : supportingSlice s y ∈ faces s := by
  rintro ⟨x, hx, he⟩
  refine ⟨innerSL ℝ y, ?_⟩
  ext z
  simp only [supportingSlice, mem_ofPred_eq, innerSL_apply_apply]
  have hle (w : Space) (hw : w ∈ hull s) : inner ℝ y w ≤ 1 := by
    simpa only [real_inner_comm y w] using (hy w hw : inner ℝ w y ≤ 1)
  exact ⟨fun ⟨hz, hz'⟩ => ⟨hz, hz' ▸ hle⟩, fun ⟨hz, hmax⟩ =>
    ⟨hz, (hle _ hz).antisymm (he ▸ hmax x hx)⟩⟩

private theorem span_slice_finrank {T : Set Space} {l : StrongDual ℝ Space}
    (hn : T.Nonempty) (hl : ∀ x ∈ T, l x = 1) :
    Module.finrank ℝ (Submodule.span ℝ T) = faceDim T + 1 := by
  obtain ⟨x, hx⟩ := hn
  let D := (affineSpan ℝ T).direction
  have hker : D ≤ l.toLinearMap.ker := by
    change (affineSpan ℝ T).direction ≤ _
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hx, Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    change l (z - x) = 0
    rw [map_sub, hl z hz, hl x hx, sub_self]
  have hx0 : x ≠ 0 := by
    intro h
    simpa [h] using hl x hx
  have hspan : Submodule.span ℝ T = (ℝ ∙ x) ⊔ D := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro z hz
      refine Submodule.mem_sup.mpr ⟨x, Submodule.mem_span_singleton_self x, z - x, ?_, by abel⟩
      exact AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hz) (mem_affineSpan ℝ hx)
    · apply sup_le (Submodule.span_mono (singleton_subset_iff.mpr hx))
      change (affineSpan ℝ T).direction ≤ _
      rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hx, Submodule.span_le]
      rintro _ ⟨z, hz, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span hz) (Submodule.subset_span hx)
  have hinf : (ℝ ∙ x) ⊓ D = ⊥ := by
    apply bot_unique
    intro z hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz.1
    have hz' := hker hz.2
    change l (a • x) = 0 at hz'
    simp [hl x hx] at hz'
    simp [hz']
  have he := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ x) D
  rw [← hspan, hinf, finrank_bot, add_zero, finrank_span_singleton hx0, add_comm] at he
  exact he

private theorem extreme_polar_iff {s : Finset Space} {y : Space}
    (hy : y ∈ polarSet (hull s)) :
    y ∈ (polarSet (hull s)).extremePoints ℝ ↔ supportingSlice s y ∈ facesOfDim s 2 := by
  let T := supportingSlice s y
  let B := T ∩ (s : Set Space)
  have hface : T ∈ faces s := supportingSlice_face hy
  have hdim : faceDim T = faceDim B := by
    unfold faceDim
    conv_lhs => rw [eq_convexHull_inter_of_mem_faces hface, affineSpan_convexHull]
  have hspan : y ∈ (polarSet (hull s)).extremePoints ℝ ↔ Submodule.span ℝ B = ⊤ := by
    rw [polar_hull, extreme_halfspaces]
    refine ⟨fun ⟨_, hv⟩ => ?_, fun h => ⟨polar_hull s ▸ hy, ?_⟩⟩
    · by_contra hn
      obtain ⟨x, -, hx⟩ := Set.not_subset.mp
        (show ¬ (⊤ : Submodule ℝ Space) ≤ Submodule.span ℝ B from fun h => hn (top_unique h))
      obtain ⟨l, hl, hk⟩ := Submodule.exists_le_ker_of_notMem hx
      let v := (toDual ℝ Space).symm l.toContinuousLinearMap
      have hv0 := hv v (fun i hi => by
        have hiB : (i : Space) ∈ B := ⟨⟨subset_convexHull ℝ _ i.property, by
          simpa only [innerSL_apply_apply, real_inner_comm y (i : Space)] using hi⟩, i.property⟩
        have hiK := hk (Submodule.subset_span hiB)
        change l (i : Space) = 0 at hiK
        rw [innerSL_apply_apply, real_inner_comm v (i : Space)]
        change inner ℝ ((toDual ℝ Space).symm l.toContinuousLinearMap) (i : Space) = 0
        rwa [toDual_symm_apply])
      apply hl
      change l.toContinuousLinearMap x = 0
      rw [← toDual_symm_apply]
      change inner ℝ v x = 0
      rw [hv0, inner_zero_left]
    · intro v hv
      have hker : Submodule.span ℝ B ≤ (innerSL ℝ v).toLinearMap.ker := by
        rw [Submodule.span_le]
        rintro x ⟨⟨_, hx⟩, hxs⟩
        have h := hv ⟨x, hxs⟩ (by simpa only [innerSL_apply_apply, real_inner_comm x y] using hx)
        change innerSL ℝ v x = 0
        simpa only [innerSL_apply_apply, real_inner_comm v x] using h
      have hvv := hker (h ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ Space)))
      change inner ℝ v v = 0 at hvv
      exact inner_self_eq_zero.mp hvv
  rw [hspan]
  constructor
  · intro h
    have hn : B.Nonempty := by
      by_contra he
      have hb : B = ∅ := not_nonempty_iff_eq_empty.mp he
      have hdim' := congrArg (fun D : Submodule ℝ Space => Module.finrank ℝ D) h
      rw [hb, Submodule.span_empty, finrank_bot, finrank_top, finrank_euclideanSpace,
        Fintype.card_fin] at hdim'
      omega
    have hh := span_slice_finrank (l := innerSL ℝ y) hn (fun x hx => hx.1.2)
    rw [h, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hh
    exact ⟨hface, hn.mono inter_subset_left, by change faceDim T = 2; omega⟩
  · rintro ⟨_, hn, hd⟩
    have hn' : B.Nonempty := by
      change T.Nonempty at hn
      rwa [eq_convexHull_inter_of_mem_faces hface, convexHull_nonempty_iff] at hn
    apply Submodule.eq_top_of_finrank_eq
    change faceDim T = 2 at hd
    rw [span_slice_finrank (l := innerSL ℝ y) hn' (fun x hx => hx.1.2), ← hdim, hd]
    simp [finrank_euclideanSpace]


private theorem support_positive {P : Set Space} (hP : (0 : Space) ∈ interior P)
    {l : StrongDual ℝ Space} (hl : l ≠ 0) : ∃ x ∈ P, 0 < l x := by
  let v := (toDual ℝ Space).symm l
  have hv : v ≠ 0 := by
    intro he
    apply hl
    apply (toDual ℝ Space).symm.injective
    change v = (toDual ℝ Space).symm 0
    rw [map_zero]
    exact he
  have hpos : 0 < l v := by
    rw [← toDual_symm_apply]
    exact real_inner_self_pos.mpr hv
  have hcont : Continuous (fun t : ℝ => t • v) := by fun_prop
  have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • v ∈ P := by
    have hh : P ∈ 𝓝 ((0 : ℝ) • v) := by simpa using mem_interior_iff_mem_nhds.mp hP
    exact hcont.continuousAt hh
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, htP, ht0⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and ht).exists
  exact ⟨t • v, htP, by simpa [map_smul] using mul_pos ht0 hpos⟩

private theorem polar_vertex_count {s : Finset Space} (h : (0 : Space) ∈ interior (hull s)) :
    ((polarSet (hull s)).extremePoints ℝ).ncard = faceNumber s 2 := by
  classical
  apply Set.BijOn.ncard_eq (f := supportingSlice s)
  refine ⟨fun y hy => (extreme_polar_iff hy.1).mp hy, ?_, ?_⟩
  · intro y hy z hz he
    have hy' := (extreme_halfspaces.mp (polar_hull s ▸ hy)).2
    apply sub_eq_zero.mp
    apply hy'
    intro i hi
    have hmem : (i : Space) ∈ supportingSlice s y :=
      ⟨subset_convexHull ℝ _ i.property, by
        simpa only [innerSL_apply_apply, real_inner_comm y (i : Space)] using hi⟩
    have hmem' : (i : Space) ∈ supportingSlice s z := he ▸ hmem
    have hz' : innerSL ℝ (i : Space) z = 1 := by
      rw [innerSL_apply_apply, real_inner_comm z (i : Space)]
      exact hmem'.2
    rw [map_sub, hi, hz', sub_self]
  · rintro F hF
    obtain ⟨x, hx⟩ := hF.2.1
    obtain ⟨l, hl⟩ := hF.1 hF.2.1
    have hmax : ∀ z ∈ hull s, l z ≤ l x := (hl ▸ hx).2
    have hl0 : l ≠ 0 := by
      rintro rfl
      have hf : F = hull s := by simpa using hl
      have he := hF.2.2
      change faceDim F = 2 at he
      rw [hf] at he
      have := full_dim ⟨0, h⟩
      change faceDim (hull s) = 3 at this
      omega
    obtain ⟨z, hz, hzpos⟩ := support_positive h hl0
    have hpos : 0 < l x := hzpos.trans_le (hmax z hz)
    let y := (l x)⁻¹ • (toDual ℝ Space).symm l
    have hval (w : Space) : inner ℝ y w = l w / l x := by
      simp [y, real_inner_smul_left, toDual_symm_apply, div_eq_mul_inv, mul_comm]
    have hy : y ∈ polarSet (hull s) := by
      intro w hw
      rw [real_inner_comm y w, hval, div_le_iff₀ hpos, one_mul]
      exact hmax w hw
    have hS : supportingSlice s y = F := by
      ext w
      rw [hl]
      change (w ∈ hull s ∧ inner ℝ y w = 1) ↔
        (w ∈ hull s ∧ ∀ u ∈ hull s, l u ≤ l w)
      rw [hval, div_eq_iff hpos.ne', one_mul]
      exact ⟨fun ⟨hw, hwx⟩ => ⟨hw, hwx ▸ hmax⟩, fun ⟨hw, hwm⟩ =>
        ⟨hw, (hmax w hw).antisymm (hwm x (hF.1.subset hx))⟩⟩
    exact ⟨y, (extreme_polar_iff hy).mpr (hS.symm ▸ hF), hS⟩

private theorem polar_realization {s : Finset Space} (h : (0 : Space) ∈ interior (hull s)) :
    ∃ t : Finset Space, (0 : Space) ∈ interior (hull t) ∧
      faceNumber t 0 = faceNumber s 2 ∧ faceNumber t 2 = faceNumber s 0 := by
  classical
  let l (x : ↥(s : Set Space)) := innerSL ℝ (x : Space)
  have hk : IsCompact (halfspaces l (fun _ => 1)) := polar_hull s ▸ polar_compact h
  obtain ⟨t, ht⟩ := halfspaces_polytope l (fun _ => 1) hk
  have hp : hull t = polarSet (hull s) := ht.trans (polar_hull s).symm
  have ht0 : (0 : Space) ∈ interior (hull t) := by
    rw [ht]
    exact halfspaces_mem_interior (fun i => by simp [l])
  refine ⟨t, ht0, ?_, ?_⟩
  · rw [← vertices_eq_faceNumber, hp]
    exact polar_vertex_count h
  · rw [← polar_vertex_count ht0, hp, polar_bipolar (interior_subset h)]
    exact vertices_eq_faceNumber s

private theorem exposed_translate {P F : Set Space} (h : IsExposed ℝ P F) (c : Space) :
    IsExposed ℝ ((· + c) '' P) ((· + c) '' F) := by
  intro hn
  obtain ⟨l, hl⟩ := h (image_nonempty.mp hn)
  refine ⟨l, ?_⟩
  rw [hl]
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxmax⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa only [map_add, add_le_add_iff_right] using hxmax z hz
  · rintro ⟨⟨x, hx, rfl⟩, hxmax⟩
    refine ⟨x, ⟨hx, fun z hz => ?_⟩, rfl⟩
    simpa only [map_add, add_le_add_iff_right] using hxmax (z + c) ⟨z, hz, rfl⟩

private theorem face_translate_dim (F : Set Space) (c : Space) :
    faceDim ((· + c) '' F) = faceDim F := by
  let e := (AffineEquiv.vaddConst ℝ c).toAffineMap
  change faceDim (e '' F) = faceDim F
  unfold faceDim
  rw [← AffineSubspace.map_span, AffineSubspace.map_direction]
  change Module.finrank ℝ ((affineSpan ℝ F).direction.map LinearMap.id) = _
  rw [Submodule.map_id]

private theorem translate_center {s : Finset Space} {c : Space} (hc : c ∈ interior (hull s)) :
    ∃ t : Finset Space, (0 : Space) ∈ interior (hull t) ∧
      ∀ k, faceNumber t k = faceNumber s k := by
  classical
  let t := s.image (· + -c)
  let e := (AffineIsometryEquiv.vaddConst ℝ (-c))
  have he : hull t = (· + -c) '' hull s := by
    unfold hull
    rw [Finset.coe_image]
    exact e.toAffineEquiv.toAffineMap.image_convexHull (s : Set Space) |>.symm
  refine ⟨t, ?_, fun k => ?_⟩
  · rw [he]
    change (0 : Space) ∈ interior (e.toHomeomorph '' hull s)
    rw [← e.toHomeomorph.image_interior]
    exact ⟨c, hc, by change c + -c = 0; simp⟩
  · symm
    apply Set.BijOn.ncard_eq (f := fun F => (· + -c) '' F)
    have hinj : Function.Injective (fun x : Space => x + -c) :=
      fun _ _ h => add_right_cancel h
    refine ⟨?_, fun _ _ _ _ h => hinj.image_injective h, ?_⟩
    · rintro F ⟨hF, hn, hdim⟩
      refine ⟨?_, hn.image _, (face_translate_dim F _).trans hdim⟩
      change IsExposed ℝ (hull t) _
      rw [he]
      exact exposed_translate hF (-c)
    · rintro G ⟨hG, hn, hdim⟩
      have hh (A : Set Space) : (· + c) '' ((· + -c) '' A) = A := by
        rw [Set.image_image]
        simp
      have hh' (A : Set Space) : (· + -c) '' ((· + c) '' A) = A := by
        rw [Set.image_image]
        simp
      have hP : (· + c) '' hull t = hull s := by rw [he, hh]
      refine ⟨(· + c) '' G, ⟨?_, hn.image _, (face_translate_dim G _).trans hdim⟩, hh' G⟩
      change IsExposed ℝ (hull s) _
      rw [← hP]
      exact exposed_translate hG c

private theorem dual_realization {s : Finset Space} (hs : (interior (hull s)).Nonempty) :
    ∃ t : Finset Space, (interior (hull t)).Nonempty ∧
      faceNumber t 0 = faceNumber s 2 ∧ faceNumber t 2 = faceNumber s 0 := by
  obtain ⟨c, hc⟩ := hs
  obtain ⟨r, hr, he⟩ := translate_center hc
  obtain ⟨t, ht, hv, hf⟩ := polar_realization hr
  exact ⟨t, ⟨0, ht⟩, hv.trans (he 2), hf.trans (he 0)⟩


private theorem slice_isExposed {ι : Type*} {l : ι → StrongDual ℝ Space}
    {b : ι → ℝ} (i : ι) :
    IsExposed ℝ (halfspaces l b) {x ∈ halfspaces l b | l i x = b i} := by
  rintro ⟨x, hx, he⟩
  refine ⟨l i, ?_⟩
  ext y
  exact ⟨fun ⟨hy, hy'⟩ => ⟨hy, hy' ▸ fun z hz => hz i⟩,
    fun ⟨hy, hmax⟩ => ⟨hy, (hy i).antisymm (he ▸ hmax x hx)⟩⟩

private theorem dim_ker {l : StrongDual ℝ Space} (hl : l ≠ 0) :
    Module.finrank ℝ l.toLinearMap.ker = 2 := by
  have hmap : l.toLinearMap ≠ 0 := fun h => hl (ContinuousLinearMap.ext fun x =>
    DFunLike.congr_fun h x)
  have h := l.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hmap),
    finrank_top, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin] at h
  omega

private theorem slice_dim_of_strict {ι : Type*} [Finite ι] {l : ι → StrongDual ℝ Space}
    {b : ι → ℝ} {i : ι} (hl : l i ≠ 0) {x : Space} (hx : l i x = b i)
    (hstrict : ∀ j, j ≠ i → l j x < b j) :
    faceDim {y ∈ halfspaces l b | l i y = b i} = 2 := by
  classical
  let F := {y ∈ halfspaces l b | l i y = b i}
  have hxF : x ∈ F := ⟨fun j => by
    rcases eq_or_ne j i with rfl | hne
    · exact hx.le
    · exact (hstrict j hne).le, hx⟩
  have hdir : (affineSpan ℝ F).direction = (l i).toLinearMap.ker := by
    apply le_antisymm
    · rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hxF, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      change l i (y - x) = 0
      rw [map_sub, hy.2, hx, sub_self]
    · intro v hv
      have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • v ∈ F := by
        have he : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j, l j (x + t • v) ≤ b j := by
          apply eventually_all.mpr
          intro j
          rcases eq_or_ne j i with rfl | hne
          · change l j v = 0 at hv
            exact Eventually.of_forall (fun t => by simp [map_smul, hx, hv])
          · have hcont : Continuous (fun t : ℝ => l j (x + t • v)) := by fun_prop
            have hlt : l j (x + (0 : ℝ) • v) < b j := by simpa using hstrict j hne
            exact (hcont.continuousAt.eventually_lt continuousAt_const hlt).mono
              (fun _ h => h.le)
        filter_upwards [he] with t ht
        change l i v = 0 at hv
        exact ⟨ht, by simp [map_smul, hx, hv]⟩
      have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      obtain ⟨t, htF, ht⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and hpos).exists
      have hv' := AffineSubspace.vsub_mem_direction
        (mem_affineSpan ℝ htF) (mem_affineSpan ℝ hxF)
      change x + t • v - x ∈ _ at hv'
      have heq : x + t • v - x = t • v := by abel
      rw [heq] at hv'
      simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using
        Submodule.smul_mem (affineSpan ℝ F).direction t⁻¹ hv'
  unfold faceDim
  rw [hdir, dim_ker hl]

private theorem facet_is_slice {ι : Type*} [Finite ι] {s : Finset Space}
    {l : ι → StrongDual ℝ Space} {b : ι → ℝ} (hs : hull s = halfspaces l b)
    (hl : ∀ i, l i ≠ 0) (hfull : (interior (hull s)).Nonempty)
    {F : Set Space} (hF : F ∈ facesOfDim s 2) :
    ∃ i, F = {x ∈ halfspaces l b | l i x = b i} := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨hf, ⟨p, hp⟩, hd⟩ := hF
  have hsub (x) (hx : x ∈ F) : x ∈ halfspaces l b := hs ▸ hf.subset hx
  have hconv := hf.convex (convex_convexHull ℝ _)
  have hnint : ∀ x ∈ F, x ∉ interior (halfspaces l b) := by
    intro x hx hx'
    obtain ⟨g, hg⟩ := hf ⟨x, hx⟩
    let a := (toDual ℝ Space).symm g
    have hg0 : g ≠ 0 := by
      rintro rfl
      have he : F = hull s := by simpa using hg
      change faceDim F = 2 at hd
      rw [he] at hd
      have hdim := full_dim hfull
      change faceDim (hull s) = 3 at hdim
      omega
    have hpos : 0 < g a := by
      rw [← toDual_symm_apply]
      apply real_inner_self_pos.mpr
      intro ha
      apply hg0
      apply (toDual ℝ Space).symm.injective
      change a = (toDual ℝ Space).symm 0
      rw [map_zero]
      exact ha
    have hcont : Continuous (fun t : ℝ => x + t • a) := by fun_prop
    have hxnh : halfspaces l b ∈ 𝓝 (x + (0 : ℝ) • a) := by
      simpa using mem_interior_iff_mem_nhds.mp hx'
    have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • a ∈ halfspaces l b :=
      hcont.continuousAt hxnh
    have ht : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, htP, ht0⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and ht).exists
    have htP' : x + t • a ∈ hull s := by rwa [hs]
    have hle := (hg ▸ hx).2 (x + t • a) htP'
    norm_num [map_smul] at hle
    linarith [mul_pos ht0 hpos]
  have hactive : ∃ i, ∀ x ∈ F, l i x = b i := by
    by_contra! he
    have hstrict : ∀ i, ∃ x ∈ F, l i x < b i := by
      intro i
      obtain ⟨x, hx, hi⟩ := he i
      exact ⟨x, hx, (hsub x hx i).lt_of_ne hi⟩
    have hmix (A : Finset ι) : ∃ x ∈ F, ∀ i ∈ A, l i x < b i := by
      induction A using Finset.induction_on with
      | empty => exact ⟨p, hp, by simp⟩
      | insert i A hi ih =>
        obtain ⟨x, hx, hxA⟩ := ih
        obtain ⟨y, hy, hyi⟩ := hstrict i
        refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y,
          hconv hx hy (by norm_num) (by norm_num) (by norm_num), ?_⟩
        intro j hj
        simp only [map_add, map_smul, smul_eq_mul]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · linarith [hsub x hx j, hyi]
        · linarith [hxA j hj, hsub y hy j]
    obtain ⟨x, hx, hlt⟩ := hmix Finset.univ
    exact hnint x hx (halfspaces_mem_interior fun i => hlt i (Finset.mem_univ _))
  obtain ⟨i, hi⟩ := hactive
  let G := {x ∈ halfspaces l b | l i x = b i}
  have hFG : F ⊆ G := fun x hx => ⟨hsub x hx, hi x hx⟩
  have hG : G ∈ faces s := by
    change IsExposed ℝ (hull s) G
    rw [hs]
    exact slice_isExposed i
  have hGi : affineSpan ℝ G ≤ AffineSubspace.mk' p (l i).toLinearMap.ker := by
    apply affineSpan_le.mpr
    intro x hx
    change x ∈ AffineSubspace.mk' p (l i).toLinearMap.ker
    rw [AffineSubspace.mem_mk']
    change l i (x - p) = 0
    rw [map_sub, hx.2, hi p hp, sub_self]
  have hdim : faceDim G ≤ 2 := by
    have h := Submodule.finrank_mono (AffineSubspace.direction_le hGi)
    rw [AffineSubspace.direction_mk', dim_ker (hl i)] at h
    exact h
  have hle := affineSpan_mono ℝ hFG
  have hdir : (affineSpan ℝ F).direction = (affineSpan ℝ G).direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (by
      change faceDim F = faceDim G
      have h := Submodule.finrank_mono (AffineSubspace.direction_le hle)
      change faceDim F ≤ faceDim G at h
      omega)
  have hspan := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    (Nonempty.mono (subset_affineSpan ℝ F) ⟨p, hp⟩) hle
  exact ⟨i, (face_span_eq hf).symm.trans (hspan ▸ face_span_eq hG)⟩


private def point (x y z : ℝ) : Space := WithLp.toLp 2 ![x, y, z]

private theorem point_zero (x y z : ℝ) : point x y z 0 = x := rfl

private theorem point_one (x y z : ℝ) : point x y z 1 = y := rfl

private theorem point_two (x y z : ℝ) : point x y z 2 = z := rfl

private theorem point_coord (p : Space) : point (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

private theorem point_mix (a b x y z x' y' z' : ℝ) :
    a • point x y z + b • point x' y' z' =
      point (a * x + b * x') (a * y + b * y') (a * z + b * z') := by
  ext i
  fin_cases i <;> rfl

private theorem mem_of_mix {A : Set Space} (hA : Convex ℝ A) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {x y z x' y' z' : ℝ} (h : point x y z ∈ A) (h' : point x' y' z' ∈ A) :
    point (a * x + b * x') (a * y + b * y') (a * z + b * z') ∈ A := by
  rw [← point_mix]
  exact hA h h' ha hb hab

private theorem mem_between {A : Set Space} (hA : Convex ℝ A) {v w : Space}
    (hv : v ∈ A) (hw : w ∈ A) {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    {f : ℝ → Space} (hlin : ∀ r s : ℝ, r + s = 1 → f (r * a + s * b) = r • v + s • w)
    (hva : f a = v) : f t ∈ A := by
  rcases eq_or_lt_of_le (hat.trans htb) with he | hlt
  · obtain rfl : t = a := le_antisymm (he ▸ htb) hat
    exact hva ▸ hv
  · let s := (t - a) / (b - a)
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hat) (sub_pos.mpr hlt).le
    have hs' : s ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
    have he : (1 - s) * a + s * b = t := by
      have hh : s * (b - a) = t - a := div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')
      linarith only [hh]
    rw [← he, hlin _ _ (by ring)]
    exact hA hv hw (sub_nonneg.mpr hs') hs (by ring)

-- At height zero the lower edges have distinct breakpoints. At height one the
-- breakpoints past q coincide with the rightmost point, retaining just q lower edges.
private noncomputable def breakpoint (q : ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  (1 - z) * i + z * (min i q : ℕ)

private noncomputable def offset (q : ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, breakpoint q z (j + 1)

private noncomputable def lowerLine (q i : ℕ) (x z : ℝ) : ℝ :=
  ((i : ℝ) + 1) * x - offset q z i

private noncomputable def cap (n q : ℕ) (z : ℝ) : ℝ :=
  lowerLine q n (breakpoint q z (n + 1)) z

private theorem breakpoint_zero (q : ℕ) (z : ℝ) : breakpoint q z 0 = 0 := by
  simp [breakpoint]

private theorem breakpoint_bottom (q i : ℕ) : breakpoint q 0 i = i := by simp [breakpoint]

private theorem breakpoint_top (q i : ℕ) : breakpoint q 1 i = (min i q : ℕ) := by
  simp [breakpoint]

private theorem breakpoint_monotone {q : ℕ} {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    Monotone (breakpoint q z) := by
  intro i j hij
  unfold breakpoint
  gcongr

private theorem breakpoint_lt {q i j : ℕ} {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) (hij : i < j) :
    breakpoint q z i < breakpoint q z j := by
  have h₁ : (1 - z) * i < (1 - z) * j :=
    mul_lt_mul_of_pos_left (by exact_mod_cast hij) (sub_pos.mpr hz')
  have h₂ : z * (min i q : ℕ) ≤ z * (min j q : ℕ) := by gcongr
  exact add_lt_add_of_lt_of_le h₁ h₂

private theorem lower_succ (q i : ℕ) (x z : ℝ) :
    lowerLine q (i + 1) x z = lowerLine q i x z + (x - breakpoint q z (i + 1)) := by
  simp only [lowerLine, offset, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  ring

private theorem lower_zero (q : ℕ) (x z : ℝ) : lowerLine q 0 x z = x := by
  simp [lowerLine, offset]

private theorem lower_le_left {q i j : ℕ} {z x : ℝ} (h : Monotone (breakpoint q z))
    (hji : j ≤ i) (hx : breakpoint q z i ≤ x) : lowerLine q j x z ≤ lowerLine q i x z := by
  induction i, hji using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    rw [lower_succ]
    exact (ih ((h (Nat.le_succ i)).trans hx)).trans (by linarith)

private theorem lower_le_right {q i j : ℕ} {z x : ℝ} (h : Monotone (breakpoint q z))
    (hij : i ≤ j) (hx : x ≤ breakpoint q z (i + 1)) : lowerLine q j x z ≤ lowerLine q i x z := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [lower_succ]
    have hxp := hx.trans (h (Nat.succ_le_succ hj))
    linarith

private theorem lower_max {q i j : ℕ} {z x : ℝ} (h : Monotone (breakpoint q z))
    (hx : breakpoint q z i ≤ x) (hx' : x ≤ breakpoint q z (i + 1)) :
    lowerLine q j x z ≤ lowerLine q i x z := by
  rcases le_total j i with hj | hj
  · exact lower_le_left h hj hx
  · exact lower_le_right h hj hx'

private theorem lower_strict {q i j : ℕ} {z x : ℝ} (h : Monotone (breakpoint q z))
    (hx : breakpoint q z i < x) (hx' : x < breakpoint q z (i + 1)) (hj : j ≠ i) :
    lowerLine q j x z < lowerLine q i x z := by
  rcases lt_or_gt_of_ne hj with hj | hj
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hj))
    rw [lower_succ]
    have hh := lower_le_left h (Nat.le_of_lt_succ hj) ((h (Nat.le_succ k)).trans hx.le)
    linarith
  · have hh := lower_le_right h (Nat.succ_le_of_lt hj)
      (hx'.le.trans (h (Nat.le_succ (i + 1))))
    rw [lower_succ] at hh
    linarith

private theorem lower_below_cap {n q i : ℕ} {z x : ℝ} (h : Monotone (breakpoint q z))
    (hi : i ≤ n) (hx : x < breakpoint q z (n + 1)) :
    lowerLine q i x z < cap n q z := by
  have hle := lower_le_left h hi (h (Nat.le_succ n) : breakpoint q z n ≤ _)
  have hlt : lowerLine q i x z < lowerLine q i (breakpoint q z (n + 1)) z := by
    unfold lowerLine
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left hx (by positivity)) _
  exact hlt.trans_le hle

private theorem cap_pos {n q : ℕ} {z : ℝ} (h : Monotone (breakpoint q z))
    (hr : 0 < breakpoint q z (n + 1)) : 0 < cap n q z := by
  have hle := lower_le_left h (Nat.zero_le n) (h (Nat.le_succ n))
  rw [lower_zero] at hle
  exact hr.trans_le hle

private abbrev Constraints (n : ℕ) := Fin 4 ⊕ Fin (n + 1)

private noncomputable def coordinate (i : Fin 3) : StrongDual ℝ Space :=
  PiLp.proj _ _ i

private theorem coordinate_apply (i : Fin 3) (p : Space) : coordinate i p = p i := rfl

private noncomputable def wall (n q : ℕ) : Constraints n → StrongDual ℝ Space
  | .inl i => ![-coordinate 2, coordinate 2, -coordinate 0,
      coordinate 1 - (cap n q 1 - cap n q 0) • coordinate 2] i
  | .inr i => ((i.val : ℝ) + 1) • coordinate 0 - coordinate 1 -
      (offset q 1 i - offset q 0 i) • coordinate 2

private noncomputable def height (n q : ℕ) : Constraints n → ℝ
  | .inl i => ![0, 1, 0, cap n q 0] i
  | .inr i => offset q 0 i

private theorem breakpoint_affine (q i : ℕ) (z : ℝ) :
    breakpoint q z i = (1 - z) * breakpoint q 0 i + z * breakpoint q 1 i := by
  simp [breakpoint]

private theorem offset_affine (q i : ℕ) (z : ℝ) :
    offset q z i = (1 - z) * offset q 0 i + z * offset q 1 i := by
  simp only [offset, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => breakpoint_affine q (j + 1) z

private theorem corner_affine (q i j : ℕ) (z : ℝ) :
    lowerLine q i (breakpoint q z j) z =
      (1 - z) * lowerLine q i (breakpoint q 0 j) 0 + z * lowerLine q i (breakpoint q 1 j) 1 := by
  unfold lowerLine
  rw [breakpoint_affine q j z, offset_affine q i z]
  ring

private theorem cap_affine (n q : ℕ) (z : ℝ) :
    cap n q z = (1 - z) * cap n q 0 + z * cap n q 1 :=
  corner_affine q n (n + 1) z

private noncomputable abbrev region (n q : ℕ) : Set Space := halfspaces (wall n q) (height n q)

private theorem mem_region {n q : ℕ} {p : Space} :
    p ∈ region n q ↔ 0 ≤ p 2 ∧ p 2 ≤ 1 ∧ 0 ≤ p 0 ∧ p 1 ≤ cap n q (p 2) ∧
      ∀ i ≤ n, lowerLine q i (p 0) (p 2) ≤ p 1 := by
  change (∀ i, wall n q i p ≤ height n q i) ↔ _
  have hcap := cap_affine n q (p 2)
  have hwall (i : Fin (n + 1)) :
      wall n q (.inr i) p ≤ height n q (.inr i) ↔ lowerLine q i (p 0) (p 2) ≤ p 1 := by
    simp only [wall, height, sub_apply, smul_apply,
      smul_eq_mul, coordinate_apply, lowerLine]
    rw [offset_affine q i (p 2)]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, fun i hi => (hwall ⟨i, Nat.lt_succ_of_le hi⟩).mp
      (h (.inr ⟨i, Nat.lt_succ_of_le hi⟩))⟩
    · simpa [wall, height, coordinate_apply] using h (.inl 0)
    · simpa [wall, height, coordinate_apply] using h (.inl 1)
    · simpa [wall, height, coordinate_apply] using h (.inl 2)
    · have hh := h (.inl 3)
      simp [wall, height, coordinate_apply] at hh
      linarith only [hh, hcap]
  · rintro ⟨hz, hz', hx, hy, h⟩ (i | i)
    · fin_cases i
      · simpa [wall, height, coordinate_apply] using hz
      · simpa [wall, height, coordinate_apply] using hz'
      · simpa [wall, height, coordinate_apply] using hx
      · simp [wall, height, coordinate_apply]
        linarith only [hy, hcap]
    · exact (hwall i).mpr (h i (Nat.le_of_lt_succ i.isLt))


private theorem wall_sub_height {n q : ℕ} (i : Constraints n) (p : Space) :
    wall n q i p - height n q i =
      match i with
      | .inl j => ![-p 2, p 2 - 1, -p 0, p 1 - cap n q (p 2)] j
      | .inr j => lowerLine q j (p 0) (p 2) - p 1 := by
  rcases i with i | i
  · fin_cases i <;> simp [wall, height, coordinate_apply]
    linarith only [cap_affine n q (p 2)]
  · simp only [wall, height, sub_apply, smul_apply,
      smul_eq_mul, coordinate_apply, lowerLine]
    rw [offset_affine q i (p 2)]
    ring

private theorem wall_nonzero {n q : ℕ} (i : Constraints n) : wall n q i ≠ 0 := by
  intro he
  rcases i with i | i
  · fin_cases i
    · have h := DFunLike.congr_fun he (point 0 0 1)
      norm_num [wall, coordinate_apply, point_two] at h
    · have h := DFunLike.congr_fun he (point 0 0 1)
      norm_num [wall, coordinate_apply, point_two] at h
    · have h := DFunLike.congr_fun he (point 1 0 0)
      norm_num [wall, coordinate_apply, point_zero] at h
    · have h := DFunLike.congr_fun he (point 0 1 0)
      norm_num [wall, coordinate_apply, point_one, point_two] at h
  · have h := DFunLike.congr_fun he (point 0 1 0)
    norm_num [wall, coordinate_apply, point_zero, point_one, point_two] at h

private noncomputable def floorCorner (q : ℕ) (z : ℝ) (i : ℕ) : Space :=
  point (breakpoint q z i) (lowerLine q i (breakpoint q z i) z) z

private noncomputable def capCorner (n q : ℕ) (z : ℝ) : Space :=
  point 0 (cap n q z) z

private theorem floorCorner_terminal (n q : ℕ) (z : ℝ) :
    floorCorner q z (n + 1) = point (breakpoint q z (n + 1)) (cap n q z) z := by
  simp [floorCorner, lower_succ, cap]

private theorem floorCorner_top_eq {q i : ℕ} (hi : q ≤ i) :
    floorCorner q 1 i = floorCorner q 1 q := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    unfold floorCorner at ih ⊢
    simp only [breakpoint_top, min_eq_right hi, min_eq_right (hi.trans (Nat.le_succ i)),
      min_self] at ih ⊢
    rw [lower_succ, breakpoint_top, min_eq_right (hi.trans (Nat.le_succ i)), sub_self, add_zero]
    exact ih

private theorem floor_mem_region {n q i : ℕ} {z : ℝ} (hi : i ≤ n + 1) (hz : 0 ≤ z)
    (hz' : z ≤ 1) : floorCorner q z i ∈ region n q := by
  have hm := breakpoint_monotone (q := q) hz hz'
  have hx : 0 ≤ breakpoint q z i := by simpa [breakpoint_zero] using hm (Nat.zero_le i)
  have hy (j : ℕ) (hj : j ≤ n) :
      lowerLine q j (breakpoint q z i) z ≤ lowerLine q i (breakpoint q z i) z :=
    lower_max hm le_rfl (hm (Nat.le_succ i))
  have hcap : lowerLine q i (breakpoint q z i) z ≤ cap n q z := by
    rcases eq_or_lt_of_le hi with he | hlt
    · subst i
      simp [cap, lower_succ]
    · have hcomp := lower_le_left hm (Nat.le_of_lt_succ hlt) (hm (Nat.le_succ n))
      unfold cap
      refine le_trans ?_ hcomp
      unfold lowerLine
      gcongr
      exact hm hi
  exact mem_region.mpr (by
    simpa only [floorCorner, point_zero, point_one, point_two] using ⟨hz, hz', hx, hcap, hy⟩)

private theorem cap_mem_region {n q : ℕ} {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    capCorner n q z ∈ region n q := by
  have hm := breakpoint_monotone (q := q) hz hz'
  have hzero : 0 ≤ breakpoint q z (n + 1) := by
    simpa [breakpoint_zero] using hm (Nat.zero_le (n + 1))
  apply mem_region.mpr
  simp only [capCorner, point_zero, point_one, point_two]
  refine ⟨hz, hz', le_rfl, le_rfl, fun i hi => ?_⟩
  have hle := lower_le_left hm hi (hm (Nat.le_succ n))
  unfold cap
  refine le_trans ?_ hle
  unfold lowerLine
  gcongr

private noncomputable def layer (n q : ℕ) (z : ℝ) (k : ℕ) : Finset Space := by
  classical
  exact insert (capCorner n q z) ((Finset.range (k + 1)).image (floorCorner q z))

private noncomputable def generators (n q : ℕ) : Finset Space := by
  classical
  exact layer n q 0 (n + 1) ∪ layer n q 1 q

private theorem layer_mem {n q k : ℕ} {z : ℝ} {p : Space} :
    p ∈ layer n q z k ↔ p = capCorner n q z ∨ ∃ i ≤ k, floorCorner q z i = p := by
  classical
  simp only [layer, Finset.mem_insert, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

-- Each slice is bounded by the upper horizontal edge and the lower chain.
-- Its corners depend affinely on height, so the two outer layers generate the region.
private theorem region_hull {n q : ℕ} (hq : q ≤ n + 1) :
    hull (generators n q) = region n q := by
  classical
  let A := hull (generators n q)
  have hA : Convex ℝ A := convex_convexHull ℝ _
  have hgen (p : Space) (hp : p ∈ generators n q) : p ∈ A :=
    subset_convexHull ℝ _ hp
  have hbottom (i : ℕ) (hi : i ≤ n + 1) : floorCorner q 0 i ∈ A := by
    apply hgen
    exact Finset.mem_union_left _ (layer_mem.mpr (Or.inr ⟨i, hi, rfl⟩))
  have htop (i : ℕ) (hi : i ≤ n + 1) : floorCorner q 1 i ∈ A := by
    rcases le_total i q with hij | hij
    · apply hgen
      exact Finset.mem_union_right _ (layer_mem.mpr (Or.inr ⟨i, hij, rfl⟩))
    · rw [floorCorner_top_eq hij]
      apply hgen
      exact Finset.mem_union_right _ (layer_mem.mpr (Or.inr ⟨q, le_rfl, rfl⟩))
  apply Subset.antisymm
  · apply convexHull_min _ (halfspaces_convex _ _)
    intro p hp
    rcases Finset.mem_union.mp hp with ha | ha
    · rcases layer_mem.mp ha with rfl | ⟨i, hi, rfl⟩
      · exact cap_mem_region (by norm_num) (by norm_num)
      · exact floor_mem_region hi (by norm_num) (by norm_num)
    · rcases layer_mem.mp ha with rfl | ⟨i, hi, rfl⟩
      · exact cap_mem_region (by norm_num) (by norm_num)
      · exact floor_mem_region (hi.trans hq) (by norm_num) (by norm_num)
  · intro p hp
    let x := p 0
    let y := p 1
    let z := p 2
    obtain ⟨hz, hz', hx, hy, hlow⟩ := mem_region.mp hp
    have hm := breakpoint_monotone (q := q) hz hz'
    have hxR : x ≤ breakpoint q z (n + 1) := by
      have h : lowerLine q n x z ≤ lowerLine q n (breakpoint q z (n + 1)) z :=
        (hlow n le_rfl).trans hy
      unfold lowerLine at h
      have hh : (↑n + 1 : ℝ) * x ≤ (↑n + 1 : ℝ) * breakpoint q z (n + 1) := by
        linarith only [h]
      exact le_of_mul_le_mul_left hh (by positivity)
    have hf (i : ℕ) (hi : i ≤ n + 1) : floorCorner q z i ∈ A := by
      have hh := mem_of_mix hA (sub_nonneg.mpr hz') hz (by ring) (hbottom i hi) (htop i hi)
      simpa only [floorCorner, ← breakpoint_affine, ← corner_affine, mul_zero, mul_one, zero_add]
        using hh
    have hc : capCorner n q z ∈ A := by
      have h₀ := hgen _ (Finset.mem_union_left _ (layer_mem.mpr (Or.inl rfl)) :
        capCorner n q 0 ∈ generators n q)
      have h₁ := hgen _ (Finset.mem_union_right _ (layer_mem.mpr (Or.inl rfl)) :
        capCorner n q 1 ∈ generators n q)
      have hh := mem_of_mix hA (sub_nonneg.mpr hz') hz (by ring) h₀ h₁
      simpa only [capCorner, ← cap_affine, mul_zero, mul_one, zero_add, add_zero] using hh
    have hex : ∃ i : ℕ, x ≤ breakpoint q z (i + 1) := ⟨n, hxR⟩
    let i := Nat.find hex
    have hi : i ≤ n := Nat.find_min' hex hxR
    have hix : breakpoint q z i ≤ x := by
      cases he : i with
      | zero => simpa [breakpoint_zero] using hx
      | succ j =>
        have hj : j < Nat.find hex := by change j < i; omega
        exact (lt_of_not_ge (Nat.find_min hex hj)).le
    have hxi : x ≤ breakpoint q z (i + 1) := Nat.find_spec hex
    have hFloor : point x (lowerLine q i x z) z ∈ A := by
      apply mem_between hA (hf i (by omega)) (hf (i + 1) (by omega)) hix hxi
        (f := fun t => point t (lowerLine q i t z) z)
      · intro r t hrt
        unfold floorCorner
        rw [point_mix, lower_succ q i (breakpoint q z (i + 1)), sub_self, add_zero]
        congr 1
        · unfold lowerLine
          linear_combination offset q z i * hrt
        · linear_combination -z * hrt
      · rfl
    have hCap : point x (cap n q z) z ∈ A := by
      have he := hf (n + 1) le_rfl
      rw [floorCorner_terminal] at he
      apply mem_between hA hc he hx hxR (f := fun t => point t (cap n q z) z)
      · intro r t hrt
        unfold capCorner
        rw [point_mix]
        congr 1 <;> first | linear_combination -cap n q z * hrt |
          linear_combination -z * hrt
      · rfl
    have hp' : point x y z ∈ A := by
      apply mem_between hA hFloor hCap (hlow i hi) hy (f := fun t => point x t z)
      · intro r t hrt
        rw [point_mix]
        congr 1 <;> first | linear_combination -x * hrt |
          linear_combination -z * hrt
      · rfl
    simpa only [x, y, z, point_coord] using hp'


private theorem extreme_of_pin {ι : Type*} [Finite ι] {l : ι → StrongDual ℝ Space}
    {b : ι → ℝ} {p : Space} (hp : p ∈ halfspaces l b)
    (h : ∀ r, (∀ i, l i p = b i → l i r = b i) → r = p) :
    p ∈ (halfspaces l b).extremePoints ℝ := by
  refine extreme_halfspaces.mpr ⟨hp, fun v hv => ?_⟩
  have he := h (p + v) (fun i hi => by rw [map_add, hi, hv i hi, add_zero])
  exact add_left_cancel (he.trans (add_zero p).symm)

private theorem left_eq {n q : ℕ} {p : Space} :
    wall n q (.inl 2) p = height n q (.inl 2) ↔ p 0 = 0 := by
  rw [← sub_eq_zero, wall_sub_height]
  simp

private theorem bottom_eq {n q : ℕ} {p : Space} :
    wall n q (.inl 0) p = height n q (.inl 0) ↔ p 2 = 0 := by
  rw [← sub_eq_zero, wall_sub_height]
  simp

private theorem top_eq {n q : ℕ} {p : Space} :
    wall n q (.inl 1) p = height n q (.inl 1) ↔ p 2 = 1 := by
  rw [← sub_eq_zero, wall_sub_height]
  simp [sub_eq_zero]

private theorem cap_eq {n q : ℕ} {p : Space} :
    wall n q (.inl 3) p = height n q (.inl 3) ↔ p 1 = cap n q (p 2) := by
  rw [← sub_eq_zero, wall_sub_height]
  simp [sub_eq_zero]

private theorem floor_eq {n q : ℕ} (i : Fin (n + 1)) {p : Space} :
    wall n q (.inr i) p = height n q (.inr i) ↔ lowerLine q i (p 0) (p 2) = p 1 := by
  rw [← sub_eq_zero, wall_sub_height]
  exact sub_eq_zero

private theorem same_layer {n q : ℕ} {p r : Space} (hp : p 2 = 0 ∨ p 2 = 1)
    (hr : ∀ i, wall n q i p = height n q i → wall n q i r = height n q i) :
    r 2 = p 2 := by
  rcases hp with hp | hp
  · exact (bottom_eq.mp (hr (.inl 0) (bottom_eq.mpr hp))).trans hp.symm
  · exact (top_eq.mp (hr (.inl 1) (top_eq.mpr hp))).trans hp.symm

private theorem capCorner_extreme {n q : ℕ} {z : ℝ} (hz : z = 0 ∨ z = 1) :
    capCorner n q z ∈ (region n q).extremePoints ℝ := by
  have hz₀ : 0 ≤ z := by rcases hz with rfl | rfl <;> norm_num
  have hz₁ : z ≤ 1 := by rcases hz with rfl | rfl <;> norm_num
  apply extreme_of_pin (cap_mem_region hz₀ hz₁)
  intro r hr
  have hz' := same_layer (n := n) (q := q)
    (by simpa only [capCorner, point_two] using hz) hr
  have hx := left_eq.mp (hr (.inl 2) (left_eq.mpr (point_zero ..)))
  have hy := cap_eq.mp (hr (.inl 3) (cap_eq.mpr (point_one ..)))
  rw [hz'] at hy
  rw [← point_coord r, hx, hy, hz']
  rfl

private theorem floorCorner_extreme {n q i : ℕ} {z : ℝ} (hi : i ≤ n + 1)
    (hz : z = 0 ∨ z = 1) : floorCorner q z i ∈ (region n q).extremePoints ℝ := by
  have hz₀ : 0 ≤ z := by rcases hz with rfl | rfl <;> norm_num
  have hz₁ : z ≤ 1 := by rcases hz with rfl | rfl <;> norm_num
  let p := floorCorner q z i
  apply extreme_of_pin (floor_mem_region hi hz₀ hz₁)
  intro r hr
  have hz' : r 2 = z := same_layer (n := n) (q := q) (p := p)
    (by simpa only [p, floorCorner, point_two] using hz) hr
  have hext (hx : r 0 = breakpoint q z i)
      (hy : r 1 = lowerLine q i (breakpoint q z i) z) : r = p := by
    rw [← point_coord r, hx, hy, hz']
    rfl
  rcases eq_or_lt_of_le hi with he | hlt
  · subst i
    have hterm : floorCorner q z (n + 1) = point (breakpoint q z (n + 1)) (cap n q z) z :=
      floorCorner_terminal n q z
    have hy := cap_eq.mp (hr (.inl 3) (cap_eq.mpr (by rw [hterm]; rfl)))
    rw [hz'] at hy
    let j : Fin (n + 1) := ⟨n, Nat.lt_succ_self _⟩
    have hcap : lowerLine q j (r 0) z = cap n q z := by
      have h := (floor_eq j).mp (hr (.inr j) ((floor_eq j).mpr (by rw [hterm]; rfl)))
      rw [hz', hy] at h
      exact h
    have hx : r 0 = breakpoint q z (n + 1) := by
      change lowerLine q n (r 0) z = cap n q z at hcap
      unfold cap lowerLine at hcap
      have hh : (↑n + 1 : ℝ) * r 0 = (↑n + 1 : ℝ) * breakpoint q z (n + 1) := by
        linarith only [hcap]
      exact mul_left_cancel₀ (by positivity) hh
    exact hext hx (by simpa [cap, lower_succ] using hy)
  · let j : Fin (n + 1) := ⟨i, hlt⟩
    have h := (floor_eq j).mp (hr (.inr j) ((floor_eq j).mpr (by rfl)))
    change lowerLine q i (r 0) (r 2) = r 1 at h
    rw [hz'] at h
    have hx : r 0 = breakpoint q z i := by
      rcases i with _ | k
      · have hleft := left_eq.mp (hr (.inl 2) (left_eq.mpr (by
          change breakpoint q z 0 = 0
          exact breakpoint_zero q z)))
        simpa only [breakpoint_zero] using hleft
      · let j' : Fin (n + 1) := ⟨k, by omega⟩
        have h' := (floor_eq j').mp (hr (.inr j') ((floor_eq j').mpr (by
          change lowerLine q k (breakpoint q z (k + 1)) z =
            lowerLine q (k + 1) (breakpoint q z (k + 1)) z
          rw [lower_succ, sub_self, add_zero])))
        change lowerLine q k (r 0) (r 2) = r 1 at h'
        rw [hz'] at h'
        rw [lower_succ] at h
        linarith only [h', h]
    exact hext hx (by rw [← hx, h])

private theorem layer_card {n q k : ℕ} {z : ℝ}
    (hbreak : ∀ i ≤ k, breakpoint q z i = i) (hcap : 0 < cap n q z) :
    (layer n q z k).card = k + 2 := by
  classical
  have hinj : Set.InjOn (floorCorner q z) (Finset.range (k + 1) : Set ℕ) := by
    intro i hi j hj he
    have hh := congrArg (fun p : Space => p 0) he
    change breakpoint q z i = breakpoint q z j at hh
    rw [hbreak i (by simpa using hi), hbreak j (by simpa using hj)] at hh
    exact_mod_cast hh
  have hnot : capCorner n q z ∉ (Finset.range (k + 1)).image (floorCorner q z) := by
    intro he
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp he
    have hh := congrArg (fun p : Space => p 0) he
    change breakpoint q z i = 0 at hh
    rw [hbreak i (by simpa using hi)] at hh
    have hi0 : i = 0 := by exact_mod_cast hh
    subst i
    have hh := congrArg (fun p : Space => p 1) he
    change lowerLine q 0 (breakpoint q z 0) z = cap n q z at hh
    rw [lower_zero, breakpoint_zero] at hh
    linarith
  rw [layer, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj,
    Finset.card_range]

private theorem generators_card {n q : ℕ} (hq : q ≤ n + 1) :
    (generators n q).card = (n + 3) + (if q = 0 then 1 else q + 2) := by
  classical
  have hdisj : Disjoint (layer n q 0 (n + 1)) (layer n q 1 q) := by
    apply Finset.disjoint_left.mpr
    intro p h₀ h₁
    have hp0 : p 2 = 0 := by
      rcases layer_mem.mp h₀ with rfl | ⟨i, hi, rfl⟩ <;> rfl
    have hp1 : p 2 = 1 := by
      rcases layer_mem.mp h₁ with rfl | ⟨i, hi, rfl⟩ <;> rfl
    linarith
  rw [generators, Finset.card_union_of_disjoint hdisj,
    layer_card (fun i _ => breakpoint_bottom q i)
      (cap_pos (breakpoint_monotone (by norm_num) (by norm_num))
        (by rw [breakpoint_bottom]; positivity))]
  split_ifs with h
  · subst q
    have he := (floorCorner_top_eq (q := 0) (i := n + 1) (by omega))
    rw [floorCorner_terminal, breakpoint_top, min_zero, Nat.cast_zero] at he
    change capCorner n 0 1 = floorCorner 0 1 0 at he
    simp [layer, he, Finset.range_one]
  · have hb : ∀ i ≤ q, breakpoint q 1 i = i := by
      intro i hi
      simp [breakpoint_top, min_eq_left hi]
    have hp : 0 < cap n q 1 :=
      cap_pos (breakpoint_monotone (by norm_num) le_rfl) (by
        rw [breakpoint_top, min_eq_right hq]
        exact_mod_cast Nat.pos_of_ne_zero h)
    rw [layer_card hb hp]

private theorem generators_vertices {n q : ℕ} (hq : q ≤ n + 1) :
    faceNumber (generators n q) 0 = (n + 3) + (if q = 0 then 1 else q + 2) := by
  classical
  rw [← vertices_eq_faceNumber, ← generators_card hq, ← ncard_coe_finset]
  congr 1
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  intro p hp
  rw [region_hull hq]
  rcases Finset.mem_union.mp hp with h | h
  · rcases layer_mem.mp h with rfl | ⟨i, hi, rfl⟩
    · exact capCorner_extreme (Or.inl rfl)
    · exact floorCorner_extreme hi (Or.inl rfl)
  · rcases layer_mem.mp h with rfl | ⟨i, hi, rfl⟩
    · exact capCorner_extreme (Or.inr rfl)
    · exact floorCorner_extreme (hi.trans hq) (Or.inr rfl)


private theorem slab_interior_point {n q : ℕ} {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hpos : 0 < breakpoint q z 1) :
    ∃ x y : ℝ, 0 < x ∧ y < cap n q z ∧ ∀ i ≤ n, lowerLine q i x z < y := by
  let x := breakpoint q z 1 / 2
  let y := (x + cap n q z) / 2
  have hm := breakpoint_monotone (q := q) hz hz'
  have hx : 0 < x := by dsimp [x]; positivity
  have hxb : x < breakpoint q z 1 := by dsimp [x]; linarith
  have hxc : x < cap n q z := by
    have h := lower_below_cap hm (Nat.zero_le n) (hxb.trans_le (hm (by omega : 1 ≤ n + 1)))
    simpa only [lower_zero] using h
  refine ⟨x, y, hx, by dsimp [y]; linarith, fun i _ => ?_⟩
  have h := lower_le_right hm (Nat.zero_le i) hxb.le
  rw [lower_zero] at h
  dsimp [y]
  linarith

private theorem strict_region_point (n q : ℕ) :
    ∃ p, ∀ j, wall n q j p < height n q j := by
  let z : ℝ := 1 / 2
  have hz : 0 < z := by norm_num [z]
  have hz' : z < 1 := by norm_num [z]
  have hb : 0 < breakpoint q z 1 := by
    simpa only [breakpoint_zero] using breakpoint_lt (q := q) hz.le hz' (by omega : 0 < 1)
  obtain ⟨x, y, hx, hy, hl⟩ := slab_interior_point (n := n) hz.le hz'.le hb
  refine ⟨point x y z, fun j => ?_⟩
  rw [← sub_neg, wall_sub_height]
  rcases j with j | j
  · fin_cases j <;> simp [point_zero, point_one, point_two] <;> linarith
  · simp only [point_zero, point_one, point_two]
    exact sub_neg.mpr (hl j (Nat.le_of_lt_succ j.isLt))

private theorem wall_witness {n q : ℕ} (j : Constraints n) (hj : j ≠ .inl 1 ∨ q ≠ 0) :
    ∃ p, wall n q j p = height n q j ∧ ∀ i, i ≠ j → wall n q i p < height n q i := by
  let z : ℝ := 1 / 2
  have hz : 0 < z := by norm_num [z]
  have hz' : z < 1 := by norm_num [z]
  have hm := breakpoint_monotone (q := q) hz.le hz'.le
  have hB : 0 < breakpoint q z (n + 1) := by
    simpa only [breakpoint_zero] using breakpoint_lt (q := q) hz.le hz' (by omega : 0 < n + 1)
  have hC := cap_pos hm hB
  rcases j with j | j
  · fin_cases j
    · have hb : 0 < breakpoint q 0 1 := by simp [breakpoint_bottom]
      obtain ⟨x, y, hx, hy, hL⟩ :=
        slab_interior_point (n := n) (by norm_num) (by norm_num) hb
      refine ⟨point x y 0, bottom_eq.mpr rfl, ?_⟩
      rintro (i | i) hi
      · rw [← sub_neg, wall_sub_height]
        fin_cases i <;> simp_all [point_zero, point_one, point_two]
      · rw [← sub_neg, wall_sub_height]
        exact sub_neg.mpr (hL i (Nat.le_of_lt_succ i.isLt))
    · have hq : q ≠ 0 := hj.resolve_left (by simp)
      have hb : 0 < breakpoint q 1 1 := by
        rw [breakpoint_top, min_eq_left (Nat.pos_of_ne_zero hq)]
        norm_num
      obtain ⟨x, y, hx, hy, hL⟩ :=
        slab_interior_point (n := n) (by norm_num) le_rfl hb
      refine ⟨point x y 1, top_eq.mpr rfl, ?_⟩
      rintro (i | i) hi
      · rw [← sub_neg, wall_sub_height]
        fin_cases i <;> simp_all [point_zero, point_one, point_two]
      · rw [← sub_neg, wall_sub_height]
        exact sub_neg.mpr (hL i (Nat.le_of_lt_succ i.isLt))
    · let y := cap n q z / 2
      have hy : 0 < y := by dsimp [y]; positivity
      have hy' : y < cap n q z := by dsimp [y]; linarith
      refine ⟨point 0 y z, left_eq.mpr rfl, ?_⟩
      rintro (i | i) hi
      · rw [← sub_neg, wall_sub_height]
        fin_cases i <;> simp_all [point_zero, point_one, point_two]
      · have hh := lower_le_right (x := 0) hm (Nat.zero_le (i : ℕ))
          (by have h := hm (by omega : 0 ≤ 1); rwa [breakpoint_zero] at h)
        rw [lower_zero] at hh
        rw [← sub_neg, wall_sub_height]
        exact sub_neg.mpr (hh.trans_lt hy)
    · let x := breakpoint q z (n + 1) / 2
      have hx : 0 < x := by dsimp [x]; positivity
      have hx' : x < breakpoint q z (n + 1) := by dsimp [x]; linarith
      refine ⟨point x (cap n q z) z, cap_eq.mpr rfl, ?_⟩
      rintro (i | i) hi
      · rw [← sub_neg, wall_sub_height]
        fin_cases i <;> simp_all [point_zero, point_one, point_two]
      · rw [← sub_neg, wall_sub_height]
        exact sub_neg.mpr (lower_below_cap hm (Nat.le_of_lt_succ i.isLt) hx')
  · let x := (breakpoint q z j + breakpoint q z (j + 1)) / 2
    let y := lowerLine q j x z
    have hlt := breakpoint_lt (q := q) hz.le hz' (Nat.lt_succ_self (j : ℕ))
    have hx : breakpoint q z j < x := by dsimp [x]; linarith
    have hx' : x < breakpoint q z (j + 1) := by dsimp [x]; linarith
    have hpos : 0 < x := by
      have h := hm (Nat.zero_le (j : ℕ))
      rw [breakpoint_zero] at h
      exact h.trans_lt hx
    have hy : y < cap n q z := lower_below_cap hm (Nat.le_of_lt_succ j.isLt)
      (hx'.trans_le (hm (Nat.succ_le_of_lt j.isLt)))
    refine ⟨point x y z, (floor_eq j).mpr rfl, ?_⟩
    rintro (i | i) hi
    · rw [← sub_neg, wall_sub_height]
      fin_cases i <;> simp_all [point_zero, point_one, point_two]
    · rw [← sub_neg, wall_sub_height]
      exact sub_neg.mpr (lower_strict hm hx hx' (fun h => hi (congrArg Sum.inr (Fin.ext h))))

private theorem generators_full {n q : ℕ} (hq : q ≤ n + 1) :
    (interior (hull (generators n q))).Nonempty := by
  obtain ⟨p, hp⟩ := strict_region_point n q
  rw [region_hull hq]
  exact ⟨p, halfspaces_mem_interior hp⟩

private theorem apex_slice (n : ℕ) :
    {p ∈ region n 0 | wall n 0 (.inl 1) p = height n 0 (.inl 1)} ⊆ {point 0 0 1} := by
  intro p hp
  have hz : p 2 = 1 := top_eq.mp hp.2
  obtain ⟨_, _, hx, hy, hL⟩ := mem_region.mp hp.1
  rw [hz] at hy hL
  have ho (i : ℕ) : offset 0 1 i = 0 := by simp [offset, breakpoint_top]
  have hc : cap n 0 1 = 0 := by simp [cap, breakpoint_top, lowerLine, ho]
  rw [hc] at hy
  have h := hL 0 (Nat.zero_le n)
  rw [lower_zero] at h
  have hx0 : p 0 = 0 := by linarith
  have hy0 : p 1 = 0 := by linarith
  exact mem_singleton_iff.mpr (by rw [← point_coord p, hx0, hy0, hz])

private theorem generators_facets {n q : ℕ} (hq : q ≤ n + 1) :
    faceNumber (generators n q) 2 = n + 4 + (if q = 0 then 0 else 1) := by
  classical
  let s := generators n q
  let J : Set (Constraints n) := {j | j ≠ .inl 1 ∨ q ≠ 0}
  let f (j : Constraints n) := {p ∈ region n q | wall n q j p = height n q j}
  have hb : BijOn f J (facesOfDim s 2) := by
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨p, hp, hlt⟩ := wall_witness j hj
      have hF : f j ∈ faces s := by
        change IsExposed ℝ (hull s) _
        rw [region_hull hq]
        exact slice_isExposed j
      refine ⟨hF, ⟨p, ?_⟩, slice_dim_of_strict (wall_nonzero j) hp hlt⟩
      exact ⟨fun i => by
        rcases eq_or_ne i j with rfl | hne
        · exact hp.le
        · exact (hlt i hne).le, hp⟩
    · intro i hi j hj h
      obtain ⟨p, hp, hlt⟩ := wall_witness i hi
      by_contra! he
      have hmem : p ∈ f i := ⟨fun k => by
        rcases eq_or_ne k i with rfl | hn
        · exact hp.le
        · exact (hlt k hn).le, hp⟩
      have hmem' : p ∈ f j := h ▸ hmem
      exact (hlt j he.symm).ne hmem'.2
    · intro F hF
      obtain ⟨j, h⟩ := facet_is_slice (region_hull hq) wall_nonzero (generators_full hq) hF
      refine ⟨j, ?_, h.symm⟩
      by_contra hj
      have he : j = .inl 1 := Classical.byContradiction fun hne => hj (Or.inl hne)
      have hq0 : q = 0 := Classical.byContradiction fun hne => hj (Or.inr hne)
      subst j
      subst q
      rw [h] at hF
      have hle := Submodule.finrank_mono (AffineSubspace.direction_le
        (affineSpan_mono ℝ (apex_slice n)))
      have hdim : faceDim (f (.inl 1)) = 2 := hF.2.2
      change faceDim (f (.inl 1)) ≤ faceDim {point 0 0 1} at hle
      have hsingle : faceDim ({point 0 0 1} : Set Space) = 0 := by simp
      rw [hsingle] at hle
      omega
  change (facesOfDim s 2).ncard = _
  rw [← hb.ncard_eq]
  by_cases hq0 : q = 0
  · have hJ : J = (univ : Set (Constraints n)) \ {Sum.inl 1} := by
      ext i
      simp [J, hq0]
    rw [hJ, ncard_sdiff (subset_univ _), ncard_singleton, ncard_univ, Nat.card_eq_fintype_card]
    simp [hq0]
    omega
  · have hJ : J = univ := by ext; simp [J, hq0]
    rw [hJ, ncard_univ, Nat.card_eq_fintype_card]
    simp [hq0]
    omega

private theorem realize_ordered {v f : ℕ} (hf : 4 ≤ f) (hfv : f ≤ v)
    (hv : v ≤ 2 * f - 4) :
    ∃ s : Finset Space, (interior (hull s)).Nonempty ∧
      faceNumber s 0 = v ∧ faceNumber s 2 = f := by
  rcases eq_or_lt_of_le hfv with rfl | hlt
  · let n := f - 4
    have hq : 0 ≤ n + 1 := Nat.zero_le _
    refine ⟨generators n 0, generators_full hq, ?_, ?_⟩
    · rw [generators_vertices hq]
      simp
      dsimp [n]
      omega
    · rw [generators_facets hq]
      simp
      dsimp [n]
      omega
  · let n := f - 5
    let q := v - f
    have hq : q ≤ n + 1 := by dsimp [q, n]; omega
    have hq0 : q ≠ 0 := by dsimp [q]; omega
    refine ⟨generators n q, generators_full hq, ?_, ?_⟩
    · rw [generators_vertices hq, ite_eq_right hq0]
      dsimp [n, q]
      omega
    · rw [generators_facets hq, ite_eq_right hq0]
      dsimp [n]
      omega

/-- **Steinitz's lemma: the f-vectors of 3-polytopes.** A triple `(f₀, f₁, f₂)` of natural
numbers is the f-vector of a 3-dimensional polytope in `ℝ^3` if and only if
`f₀ - f₁ + f₂ = 2`, `f₂ ≤ 2 f₀ - 4` and `f₀ ≤ 2 f₂ - 4` (E. Steinitz, 1906; G. M. Ziegler,
"Convex polytopes: extremal constructions and f-vector shapes", IAS/Park City Math. Ser. 14
(2004), Lemma 1.1, arXiv:math/0411400v2). The source states it for integer triples; the
conditions force `f₀, f₂ ≥ 4`, so nothing is lost by taking natural numbers. -/
public theorem steinitz_lemma (f₀ f₁ f₂ : ℕ) :
    (∃ s : Finset (EuclideanSpace ℝ (Fin 3)),
        (interior (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty ∧
          faceNumber s 0 = f₀ ∧ faceNumber s 1 = f₁ ∧ faceNumber s 2 = f₂) ↔
      ((f₀ : ℤ) - f₁ + f₂ = 2 ∧ (f₂ : ℤ) ≤ 2 * f₀ - 4 ∧ (f₀ : ℤ) ≤ 2 * f₂ - 4)
    := by
  constructor
  · rintro ⟨s, hs, rfl, rfl, rfl⟩
    obtain ⟨t, ht, hv, hf⟩ := dual_realization hs
    have h := vertices_bound ht
    rw [hv, hf] at h
    exact ⟨euler_three hs, h, vertices_bound hs⟩
  · rintro ⟨he, hf, hv⟩
    have hv₄ : 4 ≤ f₀ := by omega
    have hf₄ : 4 ≤ f₂ := by omega
    have hreal : ∃ s : Finset Space, (interior (hull s)).Nonempty ∧
        faceNumber s 0 = f₀ ∧ faceNumber s 2 = f₂ := by
      rcases le_total f₂ f₀ with h | h
      · exact realize_ordered hf₄ h (by omega)
      · obtain ⟨t, ht, htv, htf⟩ := realize_ordered hv₄ h (by omega : f₂ ≤ 2 * f₀ - 4)
        obtain ⟨s, hs, hsv, hsf⟩ := dual_realization ht
        exact ⟨s, hs, hsv.trans htf, hsf.trans htv⟩
    obtain ⟨s, hs, hv', hf'⟩ := hreal
    have h := euler_three hs
    exact ⟨s, hs, hv', by omega, hf'⟩

end MathlibExt.Geometry.Polytope.FaceNumbersWanted
