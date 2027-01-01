/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.Faces.LocalCover
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Coverage of a triangular region by the closed empty faces -/

namespace PlanarQueueNumber.Geometry.Faces

open Set Filter SimpleGraph
open scoped Topology

private theorem positive_face {V : Type*} [Finite V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hgp : GeneralPosition f) (hm : Maximal (fun K => CrossingFree K f) G) {a b : V}
    (hab : G.Adj a b) (hpop : ∃ z, 0 < orient (f a) (f b) (f z)) : ∃ c, EmptyTri f G a b c := by
  let finiteV : Fintype V := Fintype.ofFinite V
  obtain ⟨c,hc,_⟩ := existsUnique_left hgp hm hab hpop
  exact ⟨c, emptyTri_iff_leftCandidate.mpr hc⟩

private theorem covered_side {V : Type*} {G : SimpleGraph V} {f : V → ℝ × ℝ} {a b c : V}
    (h : EmptyTri f G a b c) : segment ℝ (f a) (f b) ⊆ faceUnion G f := by
  intro p hp
  refine ⟨a,b,c,h,(convex_convexHull ..).segment_subset ?_ ?_ hp⟩ <;> apply subset_convexHull <;>
    simp

private theorem flip_orient (a b p : ℝ × ℝ) : orient b a p = -orient a b p := by unfold orient; ring

private theorem cover_near_edge {V : Type*} [Finite V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hgp : GeneralPosition f) (hm : Maximal (fun K => CrossingFree K f) G) (i j k : V)
    {a b c : V} (hf : EmptyTri f G a b c) {p : ℝ × ℝ} (hn : p ∉ range f)
    (hp : p ∈ segment ℝ (f a) (f b)) : ∀ᶠ q in 𝓝 p,
      q ∈ faceUnion G f ∪ (interior (convexHull ℝ {f i, f j, f k}))ᶜ := by
  let finiteV : Fintype V := Fintype.ofFinite V
  have ne (a : V) : p ≠ f a := fun h => hn ⟨_, h.symm⟩
  have hl := eventually_mem_face_side ((orient_eq f a b c) ▸ hf.1) hp (ne a) (ne b)
  by_cases hpop : ∃ x, 0 < orient (f b) (f a) (f x)
  · obtain ⟨d,hd⟩ := positive_face hgp hm hf.2.1.symm hpop
    have hr := eventually_mem_face_side ((orient_eq f b a d) ▸ hd.1)
      (segment_symm ℝ (f a) (f b) ▸ hp) (ne b) (ne a)
    filter_upwards [hl,hr] with q hq hq'
    left
    by_cases hab : 0 ≤ orient (f a) (f b) q
    · exact ⟨a,b,c,hf,hq hab⟩
    · exact ⟨b,a,d,hd,hq' (by rw [flip_orient]; linarith)⟩
  · have hside (x : V) : 0 ≤ orient (f a) (f b) (f x) := by
      have h := not_lt.mp (fun hx => hpop ⟨x,hx⟩)
      rw [flip_orient] at h
      linarith
    have hpos : convexHull ℝ {f i, f j, f k} ⊆ {q | 0 ≤ orient (f a) (f b) q} := by
      apply convexHull_min _ (convex_nonneg_orient ..)
      rintro q (rfl | rfl | rfl) <;> apply hside
    filter_upwards [hl] with q hq
    by_cases h : 0 ≤ orient (f a) (f b) q
    · exact Or.inl ⟨a,b,c,hf,hq h⟩
    · exact Or.inr (fun hi => h (hpos (interior_subset hi)))

private theorem cover_near_face {V : Type*} [Finite V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hgp : GeneralPosition f) (hm : Maximal (fun K => CrossingFree K f) G) (i j k : V)
    {p : ℝ × ℝ} (hn : p ∉ range f) (hp : p ∈ faceUnion G f) : ∀ᶠ q in 𝓝 p,
      q ∈ faceUnion G f ∪ (interior (convexHull ℝ {f i, f j, f k}))ᶜ := by
  let finiteV : Fintype V := Fintype.ofFinite V
  obtain ⟨a,b,c,hf,ht⟩ := hp
  rcases interior_or_side hf.1.ne' ht with hi | h | h | h
  · filter_upwards [isOpen_interior.mem_nhds hi] with q hq
    exact Or.inl ⟨a,b,c,hf,interior_subset hq⟩
  · exact cover_near_edge hgp hm i j k hf hn h
  · exact cover_near_edge hgp hm i j k hf.cyclic hn h
  · exact cover_near_edge hgp hm i j k hf.cyclic.cyclic hn h

/-- **Coverage by empty faces.** For any counterclockwise triangular cycle of a finite maximal
general-position drawing, every point of its closed hull belongs to a closed empty face of the
drawing. -/
public theorem face_cover_triangle {V : Type*} [Finite V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hgp : GeneralPosition f) (hm : Maximal (fun K => CrossingFree K f) G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) (ho : 0 < orient (f a) (f b) (f c)) :
    convexHull ℝ {f a, f b, f c} ⊆ faceUnion G f := by
  let finiteV : Fintype V := Fintype.ofFinite V
  let K := convexHull ℝ {f a, f b, f c}
  let W := faceUnion G f ∪ (interior K)ᶜ
  have finiteCorners : ({f a, f b, f c} : Set (ℝ × ℝ)).Finite := (finite_singleton _).insert _
    |>.insert _
  have compactK : IsCompact K := finiteCorners.isCompact_convexHull ℝ
  have closedW : IsClosed W := (isClosed_faceUnion G f).union isOpen_interior.isClosed_compl
  have boundaryCovered {p : ℝ × ℝ} (hp : p ∈ K) (hni : p ∉ interior K) : p ∈ faceUnion G f := by
    have hp' : cross (f b-f a) (f c-f a) ≠ 0 := ((orient_eq f a b c).symm ▸ ho).ne'
    rcases interior_or_side hp' hp with hi | h | h | h
    · exact (hni hi).elim
    · obtain ⟨d,hd⟩ := positive_face hgp hm hab ⟨c,ho⟩
      exact covered_side hd h
    · obtain ⟨d,hd⟩ := positive_face hgp hm hbc ⟨a,by rwa [Geometry.orient_cyclic]⟩
      exact covered_side hd h
    · obtain ⟨d,hd⟩ := positive_face hgp hm hca ⟨b,by rwa [Geometry.orient_cyclic,
        Geometry.orient_cyclic (f a)]⟩
      exact covered_side hd h
  have rank₂ : 1 < Module.rank ℝ (ℝ × ℝ) := Module.one_lt_rank_of_one_lt_finrank (by
    rw [Module.finrank_prod]; norm_num)
  have hfin := Set.finite_range f
  have con := (hfin.countable.isConnected_compl_of_one_lt_rank rank₂).isPreconnected
  obtain ⟨p,hp⟩ := nonempty_compl.mpr (compactK.union hfin.isCompact).ne_univ
  have hseed : ((range f)ᶜ ∩ interior W).Nonempty := by
    refine ⟨p, fun h => hp (Or.inr h), mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [compactK.isClosed.isOpen_compl.mem_nhds (show p ∉ K from fun h => hp
      (Or.inl h))]
      with q hq
    exact Or.inr (fun h => hq (interior_subset h))
  have hfull : (range f)ᶜ ⊆ interior W := by
    apply con.subset_of_closure_inter_subset isOpen_interior hseed
    rintro q ⟨hq,hn⟩
    have hW := closedW.closure_subset (closure_mono interior_subset hq)
    apply mem_interior_iff_mem_nhds.mpr
    by_cases hK : q ∈ K
    · exact cover_near_face hgp hm a b c hn (hW.elim id (boundaryCovered hK))
    · filter_upwards [compactK.isClosed.isOpen_compl.mem_nhds hK] with r hr
      exact Or.inr (fun h => hr (interior_subset h))
  intro q hq
  by_cases hi : q ∈ interior K
  · have hall : closure (range f)ᶜ ⊆ W := (closure_mono (hfull.trans interior_subset)).trans
      closedW.closure_subset
    rw [(hfin.countable.dense_compl ℝ).closure_eq] at hall
    exact (hall (Set.mem_univ q)).resolve_right (fun h => h hi)
  · exact boundaryCovered hq hi

end PlanarQueueNumber.Geometry.Faces
