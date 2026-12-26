/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import MathlibExt.Topology.Connected.Frontier
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.LinearAlgebra.Dual.Lemmas
import MathlibExt.Geometry.Polytope.Faces

/-!
# Euler's polyhedron formula

Choose a linear height that distinguishes the vertices. On a polygon all vertices except its
minimum and maximum have face vertices on both sides. On a horizontal section through a vertex
of intermediate height there are exactly two incident polygons crossing the level, one on each
side of the line joining the vertex to an interior point of the section.

Two geometric details matter for subdivided facets. Coning the polygons from an interior point
separates intersecting polygons even when they lie in the same plane. And mere containment of
an embedded vertex in a polygon implies it is a listed vertex: on a proper exposed side, the
frontier cover supplies a second polygon and hence a covering atomic edge.
-/

namespace MetaMathlibExt

open Finset

private theorem separatingHeight {V X : Type*} [Finite V] [AddCommGroup X] [Module ℝ X]
    (emb : V → X) (hinj : Function.Injective emb) :
    ∃ L : X →ₗ[ℝ] ℝ, Function.Injective (fun v => L (emb v)) := by
  classical
  let _ := Fintype.ofFinite V
  let I := {p : V × V // p.1 ≠ p.2}
  let d (p : I) := emb p.1.1 - emb p.1.2
  let K (p : I) : Submodule ℝ (Module.Dual ℝ X) :=
    LinearMap.ker ((Module.Dual.eval ℝ X) (d p))
  have hp (p : I) : K p ≠ ⊤ := by
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℝ
      (sub_ne_zero.mpr (hinj.ne p.property) : d p ≠ 0)
    intro he
    have hm : φ ∈ K p := he ▸ Submodule.mem_top
    exact hφ hm
  have hcard : (univ : Finset I).card < ENat.card ℝ := by
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.natCast_lt_top _
  obtain ⟨L, -, hL⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt univ K hp hcard)
  refine ⟨L, fun u v huv => ?_⟩
  by_contra h
  apply hL
  simp only [Set.mem_iUnion, mem_univ, SetLike.mem_coe, exists_prop, true_and]
  refine ⟨⟨(u, v), h⟩, ?_⟩
  change L (emb u - emb v) = 0
  simpa only [map_sub] using (sub_eq_zero.mpr (show L (emb u) = L (emb v) from huv))

private def Middle {V : Type*} (h : V → ℝ) (s : Finset V) (v : V) : Prop :=
  v ∈ s ∧ (∃ u ∈ s, h u < h v) ∧ (∃ w ∈ s, h v < h w)

private theorem middle_card {V : Type*} (h : V → ℝ) (hi : Function.Injective h)
    (s : Finset V) (hs : 2 ≤ s.card) :
    haveI := Classical.decPred (Middle h s)
    (s.filter (Middle h s)).card + 2 = s.card := by
  classical
  have hn : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, hlo⟩ := s.exists_min_image h hn
  obtain ⟨b, hb, hhi⟩ := s.exists_max_image h hn
  have hab : a ≠ b := by
    intro e
    have hsub : s ⊆ {a} := fun x hx => mem_singleton.mpr
      (hi ((e ▸ hhi x hx : h x ≤ h a).antisymm (hlo x hx)))
    have hc := card_le_card hsub
    simp only [card_singleton] at hc
    omega
  have he : s.filter (Middle h s) = s \ {a, b} := by
    ext x
    simp only [mem_filter, Middle, mem_sdiff, mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨hx, -, ⟨u, hu, hlu⟩, ⟨w, hw, hhw⟩⟩
      exact ⟨hx, fun e => (hlo u hu).not_gt (e ▸ hlu), fun e => (hhi w hw).not_gt (e ▸ hhw)⟩
    · rintro ⟨hx, hxa, hxb⟩
      exact ⟨hx, hx, ⟨a, ha, (hlo x hx).lt_of_ne (fun e => hxa (hi e).symm)⟩,
        b, hb, (hhi x hx).lt_of_ne fun e => hxb (hi e)⟩
  have hsub : ({a, b} : Finset V) ⊆ s := insert_subset ha (singleton_subset_iff.mpr hb)
  rw [he, card_sdiff_of_subset hsub, card_pair hab]
  omega

private theorem pair_count {A : Type*} [Fintype A] (r : A → Prop) [DecidablePred r]
    (h : ∃ a b, a ≠ b ∧ r a ∧ r b ∧ ∀ c, r c → c = a ∨ c = b) :
    (univ.filter r).card = 2 := by
  classical
  obtain ⟨a, b, hne, ha, hb, hall⟩ := h
  have he : univ.filter r = {a, b} := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact ⟨hall c, fun hc => hc.elim (fun e => e ▸ ha) (fun e => e ▸ hb)⟩
  rw [he, card_pair hne]

private theorem euler_of_middle_counts {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
    (height : V → ℝ) (hsep : Function.Injective height) (face : F → Finset V)
    (incident : E → F → Prop) (hv : 2 ≤ Fintype.card V) (hf : ∀ f, 2 ≤ (face f).card)
    (he : ∀ e, ∃ f g, f ≠ g ∧ incident e f ∧ incident e g ∧
      ∀ k, incident e k → k = f ∨ k = g)
    (hpolygon : ∀ f, haveI := Classical.decPred fun e => incident e f
      (univ.filter (fun e => incident e f)).card = (face f).card)
    (hslice : ∀ v, Middle height univ v → ∃ f g, f ≠ g ∧ Middle height (face f) v ∧
      Middle height (face g) v ∧ ∀ k, Middle height (face k) v → k = f ∨ k = g) :
    (Fintype.card V : ℤ) - Fintype.card E + Fintype.card F = 2 := by
  classical
  have count₁ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow incident
    (s := univ) (t := univ)
  simp only [bipartiteAbove, bipartiteBelow, hpolygon, fun e => pair_count _ (he e),
    sum_const, card_univ, smul_eq_mul] at count₁
  let m := fun f v => Middle height (face f) v
  have count₂ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow m (s := univ) (t := univ)
  have hrow (f : F) : (univ.filter (m f)).card + 2 = (face f).card := by
    have hsame : univ.filter (m f) = (face f).filter (m f) := by
      ext v
      simp only [mem_filter, mem_univ, true_and, iff_and_self]
      exact fun hm => hm.1
    rw [hsame]
    exact middle_card height hsep _ (hf f)
  have hcol (v : V) : (univ.filter (fun f => m f v)).card =
      if Middle height univ v then 2 else 0 := by
    split_ifs with h
    · exact pair_count _ (hslice v h)
    · apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro f hfv
      obtain ⟨-, ⟨u, -, hu⟩, ⟨w, -, hw⟩⟩ := (mem_filter.mp hfv).2
      exact h ⟨mem_univ _, ⟨u, mem_univ _, hu⟩, w, mem_univ _, hw⟩
  simp only [bipartiteAbove, bipartiteBelow, hcol] at count₂
  rw [← sum_filter] at count₂
  simp only [sum_const, smul_eq_mul] at count₂
  have hsum := sum_congr (s₁ := univ) rfl (fun f _ => hrow f)
  rw [sum_add_distrib] at hsum
  simp only [sum_const, card_univ, smul_eq_mul] at hsum
  have htotal := middle_card height hsep univ (by simpa using hv)
  rw [card_univ] at htotal
  rw [count₂, ← count₁] at hsum
  change (univ.filter (Middle height univ)).card * 2 + Fintype.card F * 2 =
    Fintype.card E * 2 at hsum
  omega

section Slices

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem face_support {P C : Set X} (hP : Convex ℝ P) (hC : Convex ℝ C)
    (hi : (interior P).Nonempty) (hn : C.Nonempty) (hs : C ⊆ P)
    (hb : C ∩ interior P = ∅) : ∃ L : StrongDual ℝ X, ∃ c : ℝ,
      L ≠ 0 ∧ (∀ x ∈ P, L x ≤ c) ∧ ∀ x ∈ C, L x = c := by
  obtain ⟨L, c, hL, hp, hc⟩ := geometric_hahn_banach_of_nonempty_interior hP hC
    (Set.disjoint_iff_inter_eq_empty.mpr hb).symm hi hn
  exact ⟨L, c, hL, hp, fun x hx => (hp x (hs hx)).antisymm (hc x hx)⟩

private theorem level_segment_subsingleton (L : X →ₗ[ℝ] ℝ) (t : ℝ) {a b : X}
    (hab : L a ≠ L b) : (segment ℝ a b ∩ {x | L x = t}).Subsingleton := by
  rintro p ⟨hp, ep⟩ q ⟨hq, eq⟩
  rw [segment_eq_image_lineMap] at hp hq
  obtain ⟨r, -, rfl⟩ := hp
  obtain ⟨s, -, rfl⟩ := hq
  change L _ = t at ep eq
  have e := ep.trans eq.symm
  simp only [AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul] at e
  have hrs : r = s := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (r-s) * (L a-L b) = 0 by linarith only [e])).resolve_right
    exact sub_ne_zero.mpr hab
  rw [hrs]

private theorem level_face_inter_finite {V E : Type*} [Finite V] [Finite E]
    (emb : V → X) (edges : E → V × V) (hne : ∀ e, (edges e).1 ≠ (edges e).2)
    (L : X →ₗ[ℝ] ℝ) (hi : Function.Injective (fun v => L (emb v))) (t : ℝ)
    {C D : Set X} (hc : ∀ x ∈ C, x ∈ D → (∃ v, emb v = x) ∨
      ∃ e, x ∈ segment ℝ (emb (edges e).1) (emb (edges e).2)) :
    (C ∩ D ∩ {x | L x = t}).Finite := by
  let S (e : E) := segment ℝ (emb (edges e).1) (emb (edges e).2) ∩ {x | L x = t}
  have hs (e : E) : (S e).Finite := (level_segment_subsingleton L t (hi.ne (hne e))).finite
  apply ((Set.finite_range emb).union (Set.finite_iUnion hs)).subset
  rintro x ⟨⟨hx, hx'⟩, hL⟩
  rcases hc x hx hx' with h | ⟨e, he⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_iUnion.mpr ⟨e, he, hL⟩)

/-- Two parameters on an affine line suffice to put its entire image in a subspace. -/
private theorem affine_line_contained (j : ℝ →ᵃ[ℝ] X) (A : AffineSubspace ℝ X) {a b : ℝ}
    (hab : a ≠ b) (ha : j a ∈ A) (hb : j b ∈ A) (t : ℝ) : j t ∈ A := by
  let r := (t-a)/(b-a)
  have e : AffineMap.lineMap a b r = t := by
    rw [AffineMap.lineMap_apply_module]
    change (1 - (t-a)/(b-a)) * a + ((t-a)/(b-a)) * b = t
    field_simp [sub_ne_zero.mpr hab.symm]
    ring
  rw [← e, j.apply_lineMap]
  exact AffineMap.lineMap_mem r ha hb

/-- A nonempty convex set contained in a finite union of affine subspaces lies in one of them. -/
private theorem convex_avoid_spaces {I : Type*} (A : I → AffineSubspace ℝ X)
    (s : Finset I) {C : Set X} (hC : Convex ℝ C) (hn : C.Nonempty)
    (hmiss : ∀ i ∈ s, ∃ x ∈ C, x ∉ A i) : ∃ x ∈ C, ∀ i ∈ s, x ∉ A i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hn
    exact ⟨x, hx, by simp⟩
  | insert i s _ ih =>
    obtain ⟨x, hx, hxs⟩ := ih (fun j hj => hmiss j (mem_insert_of_mem hj))
    obtain ⟨y, hy, hyi⟩ := hmiss i (mem_insert_self i s)
    let j := AffineMap.lineMap (k := ℝ) x y
    let bad (k : I) := {t : ℝ | j t ∈ A k}
    have hfin (k : I) (hk : k ∈ insert i s) : (bad k).Finite := by
      apply Set.Subsingleton.finite
      intro a ha b hb
      by_contra hne
      have hall := affine_line_contained j (A k) hne ha hb
      rcases mem_insert.mp hk with rfl | hk
      · exact hyi (by simpa [j] using hall 1)
      · exact hxs k hk (by simpa [j] using hall 0)
    obtain ⟨t, ht, hgood⟩ := (Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).exists_notMem_finite
      ((insert i s).finite_toSet.biUnion hfin)
    exact ⟨j t, hC.lineMap_mem hx hy ⟨ht.1.le, ht.2.le⟩,
      fun k hk hm => hgood (Set.mem_iUnion₂.mpr ⟨k, hk, hm⟩)⟩

private theorem between_interior_level (L : X →ₗ[ℝ] ℝ) {P : Set X} (hP : Convex ℝ P)
    (hI : (interior P).Nonempty) {a b : X} (ha : a ∈ P) (hb : b ∈ P) {t : ℝ}
    (hlt : L a < t) (hgt : t < L b) : ∃ x ∈ interior P, L x = t := by
  obtain ⟨p, hp⟩ := hI
  rcases lt_trichotomy (L p) t with h | h | h
  · have ht : t ∈ openSegment ℝ (L p) (L b) := (openSegment_eq_Ioo (h.trans hgt)).symm ▸ ⟨h, hgt⟩
    change t ∈ openSegment ℝ (L.toAffineMap p) (L.toAffineMap b) at ht
    rw [← image_openSegment ℝ L.toAffineMap] at ht
    obtain ⟨x, hx, he⟩ := ht
    exact ⟨x, hP.openSegment_interior_closure_subset_interior hp (subset_closure hb) hx, he⟩
  · exact ⟨p, hp, h⟩
  · have ht : t ∈ openSegment ℝ (L a) (L p) := (openSegment_eq_Ioo (hlt.trans h)).symm ▸ ⟨hlt, h⟩
    change t ∈ openSegment ℝ (L.toAffineMap a) (L.toAffineMap p) at ht
    rw [← image_openSegment ℝ L.toAffineMap] at ht
    obtain ⟨x, hx, he⟩ := ht
    rw [openSegment_symm] at hx
    exact ⟨x, hP.openSegment_interior_closure_subset_interior hp (subset_closure ha) hx, he⟩

private theorem crossing_point (L : X →ₗ[ℝ] ℝ) {a b : X} {t : ℝ}
    (ha : L a < t) (hb : t < L b) : ∃ x ∈ openSegment ℝ a b, L x = t := by
  have ht : t ∈ openSegment ℝ (L.toAffineMap a) (L.toAffineMap b) :=
    (openSegment_eq_Ioo (ha.trans hb)).symm ▸ ⟨ha, hb⟩
  rwa [← image_openSegment ℝ L.toAffineMap] at ht

/-- A level strictly between heights cannot cut a two-dimensional polygon in a point. -/
private theorem crossing_not_subsingleton (L : X →ₗ[ℝ] ℝ) {C : Set X}
    (hC : Convex ℝ C) (hd : 2 ≤ Module.finrank ℝ (affineSpan ℝ C).direction)
    {a b : X} (ha : a ∈ C) (hb : b ∈ C) {t : ℝ} (hlo : L a < t) (hhi : t < L b) :
    ¬ (C ∩ {x | L x = t}).Subsingleton := by
  intro hs
  let A := line[ℝ, a, b]
  obtain ⟨p, hp, hpt⟩ := crossing_point L hlo hhi
  have hp' : p ∈ C ∩ {x | L x = t} := ⟨hC.openSegment_subset ha hb hp, hpt⟩
  have hpA : p ∈ A := by
    obtain ⟨r, -, hr⟩ := openSegment_eq_image_lineMap ℝ a b ▸ hp
    exact hr ▸ AffineMap.lineMap_mem_affineSpan_pair r a b
  have extend {u z : X} (hu : u ∈ A) (huC : u ∈ C) (hzC : z ∈ C)
      (hex : ∃ q ∈ openSegment ℝ u z, L q = t) : z ∈ A := by
    obtain ⟨q, hq, hqt⟩ := hex
    have eq := hs ⟨hC.openSegment_subset huC hzC hq, hqt⟩ hp'
    rw [openSegment_eq_image_lineMap] at hq
    obtain ⟨s, hs, rfl⟩ := hq
    have h0 : AffineMap.lineMap u z (0 : ℝ) ∈ A := by simpa using hu
    simpa using affine_line_contained (AffineMap.lineMap u z) A hs.1.ne h0 (eq ▸ hpA) 1
  have hsub : affineSpan ℝ C ≤ A := by
    apply affineSpan_le.mpr
    intro z hz
    rcases lt_trichotomy (L z) t with h | h | h
    · obtain ⟨q, hq, htq⟩ := crossing_point L h hhi
      exact extend (right_mem_affineSpan_pair ℝ a b) hb hz
        ⟨q, openSegment_symm ℝ z b ▸ hq, htq⟩
    · exact (hs ⟨hz, h⟩ hp').symm ▸ hpA
    · exact extend (left_mem_affineSpan_pair ℝ a b) ha hz (crossing_point L hlo h)
  have hdim := Submodule.finrank_mono (AffineSubspace.direction_le hsub)
  have hab : a ≠ b := fun e => (hlo.trans hhi).ne (congrArg L e)
  have hline : Module.finrank ℝ A.direction = 1 := by
    change Module.finrank ℝ (line[ℝ, a, b] : AffineSubspace ℝ X).direction = 1
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  omega

/-- When all generators lie on one side, the extremal section is spanned by generators at
that height. A separating height therefore cuts out a singleton or the empty set. -/
private theorem maximum_slice_subsingleton (s : Finset X) (L : StrongDual ℝ X) (t : ℝ)
    (hinj : Set.InjOn L (s : Set X)) (hs : ∀ x ∈ s, L x ≤ t) :
    (convexHull ℝ (s : Set X) ∩ {x | L x = t}).Subsingleton := by
  let C := convexHull ℝ (s : Set X)
  let D := L.toExposed C
  have hbound : ∀ x ∈ C, L x ≤ t := fun _ hx =>
    convexHull_min (t := {x | L x ≤ t}) hs (convex_halfSpace_le L.toLinearMap.isLinear t) hx
  have hExp : D ∈ MathlibExt.Geometry.Polytope.faces s := ContinuousLinearMap.toExposed.isExposed
  have hsub : (C ∩ {x | L x = t}) ⊆ D :=
    fun x ⟨hx, eq⟩ => ⟨hx, fun z hz => (show L x = t from eq).symm ▸ hbound z hz⟩
  suffices hd : D.Subsingleton from fun _ hx _ hy => hd (hsub hx) (hsub hy)
  have hDE := MathlibExt.Geometry.Polytope.eq_convexHull_inter_of_mem_faces hExp
  have hDs : (D ∩ (s : Set X)).Subsingleton := by
    rintro x ⟨hx, hxs⟩ y ⟨hy, hys⟩
    exact hinj hxs hys ((hy.2 x hx.1).antisymm (hx.2 y hy.1))
  rw [hDE]
  rw [(hDs.convex (𝕜 := ℝ)).convexHull_eq]
  exact hDs

/-- In a two-dimensional section, parallel projection along the inward vector has a
one-dimensional quotient. Its sign distinguishes the two sides of a boundary point. -/
private theorem transverse_coordinate [FiniteDimensional ℝ X] (hd : Module.finrank ℝ X = 2)
    {p : X} (hp : p ≠ 0) : ∃ D : X →ₗ[ℝ] ℝ, ∀ z, D z = 0 ↔ ∃ a : ℝ, a • p = z := by
  let U := ℝ ∙ p
  have hdQ := Submodule.finrank_quotient_add_finrank U
  have hU : Module.finrank ℝ U = 1 := finrank_span_singleton hp
  let e : (X ⧸ U) ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_self]; omega)
  refine ⟨e.toLinearMap.comp U.mkQ, fun z => ?_⟩
  change e (U.mkQ z) = 0 ↔ _
  rw [map_eq_zero_iff _ e.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_span_singleton

private theorem positive_same_ray (D : X →ₗ[ℝ] ℝ) (p y z : X)
    (hD : ∀ w, D w = 0 ↔ ∃ a : ℝ, a • p = w) (hy : D y ≠ 0)
    (hk : 0 < D z / D y) (f g : X →ₗ[ℝ] ℝ)
    (hfp : f p < 0) (hgp : g p < 0) (hfy : f y = 0) (hgz : g z = 0)
    (hfz : f z ≤ 0) (hgy : g y ≤ 0) : z = (D z / D y) • y := by
  let k := D z / D y
  have h0 : D (z - k • y) = 0 := by simp [k, map_sub, map_smul, div_mul_cancel₀ _ hy]
  obtain ⟨c, hc⟩ := (hD _).mp h0
  have hf := congrArg f hc
  have hg := congrArg g hc
  simp only [map_smul, map_sub, hfy, hgz, smul_eq_mul, mul_zero, sub_zero, zero_sub] at hf hg
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · linarith [mul_pos_of_neg_of_neg h hfp]
    · exact h
    · linarith [mul_neg_of_pos_of_neg h hgp, mul_nonpos_of_nonneg_of_nonpos hk.le hgy]
  exact sub_eq_zero.mp (by simpa [hc0] using hc.symm)

private theorem overlap_infinite {x y z : X} (hy : y ≠ x) {k : ℝ} (hk : 0 < k)
    (he : z - x = k • (y - x)) : (segment ℝ x y ∩ segment ℝ x z).Infinite := by
  let j := AffineMap.lineMap (k := ℝ) x y
  have hj : Function.Injective j := by
    intro a b hab
    change AffineMap.lineMap x y a = AffineMap.lineMap x y b at hab
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_left_inj] at hab
    exact smul_left_injective ℝ (sub_ne_zero.mpr hy) hab
  apply Set.Infinite.mono _ ((Set.Ioo_infinite (lt_min zero_lt_one hk)).image hj.injOn)
  rintro _ ⟨r, hr, rfl⟩
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap]
  have hr1 := hr.2.trans_le (min_le_left _ _)
  have hrk := hr.2.trans_le (min_le_right _ _)
  refine ⟨⟨r, ⟨hr.1.le, hr1.le⟩, rfl⟩, r/k, ⟨(div_pos hr.1 hk).le, (div_le_one hk).mpr hrk.le⟩, ?_⟩
  simp only [j, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, he, smul_smul,
    div_mul_cancel₀ _ hk.ne']

private theorem ker_rank_two [FiniteDimensional ℝ X] (hd : Module.finrank ℝ X = 3)
    (L : X →ₗ[ℝ] ℝ) {a b : X} (hne : L a ≠ L b) : Module.finrank ℝ L.ker = 2 := by
  have hn : L (a-b) ≠ 0 := by rwa [map_sub, sub_ne_zero]
  have hsur : Function.Surjective L := fun t =>
    ⟨(t / L (a-b)) • (a-b), by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]⟩
  have hr := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_self, hd] at hr
  omega

private theorem strict_inside {P : Set X} (f : StrongDual ℝ X) (hf : f ≠ 0) (c : ℝ)
    (h : ∀ y ∈ P, f y ≤ c) {p : X} (hp : p ∈ interior P) : f p < c := by
  refine (h p (interior_subset hp)).lt_of_ne fun he => hf ?_
  have hm : IsMaxOn f P p := isMaxOn_iff.mpr fun y hy => he.symm ▸ h y hy
  exact (hm.isLocalMax (mem_interior_iff_mem_nhds.mp hp)).hasFDerivAt_eq_zero f.hasFDerivAt

/-- Let `L` be a linear functional whose kernel has dimension two, and let `p ≠ x` lie at the
same level. Suppose each convex set `C i` lies in `P`, contains `x`, lies in a supporting
hyperplane of `P` at `x` that leaves `p` strictly on the inner side, and meets the level of `x`
in a point other than `x`. Suppose also that any two of them meet in only finitely many points at
that level. Then there are at most two of them. -/
private theorem supported_germs_le_two {I : Type*} [Fintype I] [FiniteDimensional ℝ X]
    (L : X →ₗ[ℝ] ℝ) (hd : Module.finrank ℝ L.ker = 2) (P : Set X) (x p : X)
    (hpx : p ≠ x) (hpL : L p = L x) (C : I → Set X)
    (hC : ∀ i, Convex ℝ (C i)) (hsub : ∀ i, C i ⊆ P) (hx : ∀ i, x ∈ C i)
    (hsupp : ∀ i, ∃ f : StrongDual ℝ X, f p < f x ∧ (∀ z ∈ P, f z ≤ f x) ∧ ∀ z ∈ C i, f z = f x)
    (hy : ∀ i, ∃ z ∈ C i, L z = L x ∧ z ≠ x)
    (hfin : ∀ i j, i ≠ j → (C i ∩ C j ∩ {z | L z = L x}).Finite) :
    Fintype.card I ≤ 2 := by
  classical
  choose z hz hzL hzNe using hy
  choose f hf hle hfeq using hsupp
  let u : L.ker := ⟨p-x, by simp [LinearMap.mem_ker, hpL]⟩
  let w (i : I) : L.ker := ⟨z i-x, by simp [LinearMap.mem_ker, hzL]⟩
  have hu : u ≠ 0 := fun e => hpx (sub_eq_zero.mp (congrArg Subtype.val e))
  obtain ⟨D, hD⟩ := transverse_coordinate hd hu
  let g (i : I) := (f i).toLinearMap.domRestrict L.ker
  have hgu (i : I) : g i u < 0 := by
    change f i (p-x) < 0
    rw [map_sub, sub_lt_zero]
    exact hf i
  have hgw (i : I) : g i (w i) = 0 := by
    change f i (z i-x) = 0
    rw [map_sub, hfeq i _ (hz i), sub_self]
  have hgij (i j : I) : g i (w j) ≤ 0 := by
    change f i (z j-x) ≤ 0
    rw [map_sub, sub_nonpos]
    exact hle i _ (hsub j (hz j))
  have hw (i : I) : D (w i) ≠ 0 := by
    intro e
    obtain ⟨a, ha⟩ := (hD _).mp e
    have ha' := congrArg (g i) ha
    simp only [map_smul, smul_eq_mul, hgw] at ha'
    have : a = 0 := (mul_eq_zero.mp ha').resolve_right (hgu i).ne
    rw [this, zero_smul] at ha
    exact hzNe i (sub_eq_zero.mp (congrArg Subtype.val ha.symm))
  let side (i : I) := decide (0 < D (w i))
  have hi : Function.Injective side := by
    intro i j h
    by_contra hij
    have hs : 0 < D (w i) ↔ 0 < D (w j) := by simpa [side] using h
    have hk : 0 < D (w j) / D (w i) := by
      by_cases hpos : 0 < D (w i)
      · exact div_pos (hs.mp hpos) hpos
      · exact div_pos_of_neg_of_neg ((le_of_not_gt (mt hs.mpr hpos)).lt_of_ne (hw j))
          ((le_of_not_gt hpos).lt_of_ne (hw i))
    have hr := positive_same_ray D u (w i) (w j) hD (hw i) hk (g i) (g j)
      (hgu i) (hgu j) (hgw i) (hgw j) (hgij i j) (hgij j i)
    have hInf := overlap_infinite (hzNe i) hk (congrArg Subtype.val hr)
    apply hInf
    apply (hfin i j hij).subset
    rintro y ⟨hyi, hyj⟩
    refine ⟨⟨(hC i).segment_subset (hx i) (hz i) hyi, (hC j).segment_subset (hx j) (hz j) hyj⟩, ?_⟩
    change L y = L x
    rw [segment_eq_image_lineMap] at hyi
    obtain ⟨s, -, rfl⟩ := hyi
    simp only [AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul, hzL]
    ring
  simpa using Fintype.card_le_of_injective side hi

private theorem slice_germs_le_two {I : Type*} [Fintype I] [FiniteDimensional ℝ X]
    (L : X →ₗ[ℝ] ℝ) (hd : Module.finrank ℝ L.ker = 2) (P : Set X) (x p : X)
    (hp : p ∈ interior P) (hpx : p ≠ x) (hpL : L p = L x) (C : I → Set X)
    (hC : ∀ i, Convex ℝ (C i)) (hsub : ∀ i, C i ⊆ P) (hx : ∀ i, x ∈ C i)
    (hsupp : ∀ i, ∃ f : StrongDual ℝ X, f ≠ 0 ∧ (∀ z ∈ P, f z ≤ f x) ∧ ∀ z ∈ C i, f z = f x)
    (hy : ∀ i, ∃ z ∈ C i, L z = L x ∧ z ≠ x)
    (hfin : ∀ i j, i ≠ j → (C i ∩ C j ∩ {z | L z = L x}).Finite) :
    Fintype.card I ≤ 2 := by
  apply supported_germs_le_two L hd P x p hpx hpL C hC hsub hx _ hy hfin
  intro i
  obtain ⟨f,hf,hP,he⟩ := hsupp i
  exact ⟨f, strict_inside f hf _ hP hp, hP, he⟩

private theorem segment_faces_le_two {F : Type*} [Fintype F] [FiniteDimensional ℝ X]
    (hd : Module.finrank ℝ X = 3) (L : X →ₗ[ℝ] ℝ) {P : Set X} (hP : Convex ℝ P)
    (hI : (interior P).Nonempty) (C : F → Set X) (hc : ∀ f, Convex ℝ (C f))
    (hsub : ∀ f, C f ⊆ P) (hbd : ∀ f, C f ∩ interior P = ∅)
    (hspan : ∀ f, 2 ≤ Module.finrank ℝ (affineSpan ℝ (C f)).direction)
    (hfin : ∀ i j, i ≠ j → ∀ t : ℝ, (C i ∩ C j ∩ {z | L z = t}).Finite)
    {a b : X} (ha : a ∈ P) (hb : b ∈ P) (hab : L a < L b) :
    haveI := Classical.decPred fun f => segment ℝ a b ⊆ C f
    (univ.filter (fun f => segment ℝ a b ⊆ C f)).card ≤ 2 := by
  classical
  obtain ⟨t, ht₁, ht₂⟩ := exists_between hab
  obtain ⟨p, hp, hpL⟩ := between_interior_level L hP hI ha hb ht₁ ht₂
  obtain ⟨x, hx, hxL⟩ := crossing_point L ht₁ ht₂
  let S := univ.filter (fun f => segment ℝ a b ⊆ C f)
  have hseg (i : S) : segment ℝ a b ⊆ C i.val := (mem_filter.mp i.property).2
  have hxc (i : S) : x ∈ C i.val := hseg i (openSegment_subset_segment ℝ a b hx)
  by_cases hS : S.Nonempty
  · obtain ⟨f₀, hf₀⟩ := hS
    have hpx : p ≠ x := by
      rintro rfl
      have hcontra : p ∈ C f₀ ∩ interior P := ⟨hxc ⟨f₀, hf₀⟩, hp⟩
      rwa [hbd] at hcontra
    change S.card ≤ 2
    rw [← Fintype.card_coe]
    apply slice_germs_le_two L (ker_rank_two hd L hab.ne) P x p hp hpx (hpL.trans hxL.symm)
      (fun i : S => C i.val) (fun i => hc i.val) (fun i => hsub i.val) hxc
    · intro i
      obtain ⟨g, c, hg, hl, he⟩ := face_support hP (hc i.val) hI ⟨x, hxc i⟩ (hsub i.val) (hbd i.val)
      rw [← he x (hxc i)] at hl he
      exact ⟨g, hg, hl, he⟩
    · intro i
      have hns := crossing_not_subsingleton L (hc i.val) (hspan i.val)
        (hseg i (left_mem_segment ℝ a b)) (hseg i (right_mem_segment ℝ a b)) ht₁ ht₂
      by_contra! hn
      apply hns
      rintro y ⟨hy, hLy⟩ z ⟨hz, hLz⟩
      exact (hn y hy (hLy.trans hxL.symm)).trans (hn z hz (hLz.trans hxL.symm)).symm
    · intro i j hij
      exact hfin i.val j.val (mt Subtype.ext hij) (L x)
  · change S.card ≤ 2
    simp [not_nonempty_iff_eq_empty.mp hS]

private theorem middle_faces_le_two {V F : Type*} [Fintype V] [Fintype F] [FiniteDimensional ℝ X]
    (hd : Module.finrank ℝ X = 3) (emb : V → X) (L : X →ₗ[ℝ] ℝ) (face : F → Finset V)
    {P : Set X} (hP : Convex ℝ P) (hI : (interior P).Nonempty) (hvp : ∀ u, emb u ∈ P)
    (C : F → Set X) (hc : ∀ f, Convex ℝ (C f)) (hsub : ∀ f, C f ⊆ P)
    (hfc : ∀ f v, v ∈ face f → emb v ∈ C f) (hbd : ∀ f, C f ∩ interior P = ∅)
    (hspan : ∀ f, 2 ≤ Module.finrank ℝ (affineSpan ℝ (C f)).direction)
    (hfin : ∀ i j, i ≠ j → ∀ t : ℝ, (C i ∩ C j ∩ {z | L z = t}).Finite)
    (v : V) (hv : Middle (fun u => L (emb u)) univ v) :
    haveI := Classical.decPred fun f => Middle (fun u => L (emb u)) (face f) v
    (univ.filter (fun f => Middle (fun u => L (emb u)) (face f) v)).card ≤ 2 := by
  classical
  let S := univ.filter fun f => Middle (fun u => L (emb u)) (face f) v
  obtain ⟨-, ⟨a, -, ha⟩, b, -, hb⟩ := hv
  obtain ⟨p, hp, hpL⟩ := between_interior_level L hP hI (hvp a) (hvp b) ha hb
  have hm (i : S) := (mem_filter.mp i.property).2
  have hx (i : S) := hfc i.val v (hm i).1
  by_cases hn : S.Nonempty
  · obtain ⟨f, hf⟩ := hn
    have hpx : p ≠ emb v := by
      rintro rfl
      have hcontra : emb v ∈ C f ∩ interior P := ⟨hx ⟨f, hf⟩, hp⟩
      rwa [hbd f] at hcontra
    change S.card ≤ 2
    rw [← Fintype.card_coe]
    apply slice_germs_le_two L (ker_rank_two hd L (ha.trans hb).ne) P (emb v) p hp hpx hpL
      (fun i : S => C i.val) (fun i => hc _) (fun i => hsub _) hx
    · intro i
      obtain ⟨g, c, hg, hl, he⟩ := face_support hP (hc _) hI ⟨_, hx i⟩ (hsub _) (hbd _)
      exact ⟨g, hg, fun z hz => (he _ (hx i)).symm ▸ hl z hz,
        fun z hz => (he _ hz).trans (he _ (hx i)).symm⟩
    · intro i
      obtain ⟨-, ⟨u, hu, hlt⟩, w, hw, hgt⟩ := hm i
      have hns := crossing_not_subsingleton L (hc i.val) (hspan i.val)
        (hfc _ _ hu) (hfc _ _ hw) hlt hgt
      by_contra! hn
      apply hns
      rintro y ⟨hy, he⟩ z ⟨hz, he'⟩
      exact (hn _ hy he).trans (hn _ hz he').symm
    · intro i j hij
      exact hfin i.val j.val (mt Subtype.ext hij) _
  · change S.card ≤ 2
    simp [not_nonempty_iff_eq_empty.mp hn]

private theorem short_step {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) (v : X) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, x + t • v ∈ U := by
  let j (t : ℝ) := x + t • v
  have hj : Continuous j := by dsimp [j]; fun_prop
  have h₀ : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; simp
  obtain ⟨t, htu, ht⟩ := mem_closure_iff.mp h₀ _ (hU.preimage hj) (by simpa [j] using hx)
  exact ⟨t, ht, htu⟩

/-- Approach a boundary point on either prescribed side of the inward line in a level plane.
Finiteness and closedness make the face found at the perturbed point contain the original point. -/
private theorem face_on_side {F : Type*} [Finite F] {P : Set X} (hc : Convex ℝ P)
    (C : F → Set X) (hclosed : ∀ f, IsClosed (C f)) (hcover : frontier P ⊆ ⋃ f, C f)
    (L D N : X →ₗ[ℝ] ℝ) {p x u : X} (hp : p ∈ interior P) (hx : x ∈ P)
    (hpL : L p = L x) (hpD : D p = D x) (huL : L u = 0) (huD : 0 < D u)
    (hN : ∀ z ∈ P, N z ≤ N x) (hNp : N p < N x) :
    ∃ f, x ∈ C f ∧ ∃ z ∈ C f, L z = L x ∧ D x < D z := by
  classical
  let B := ⋃ i : {i : F // x ∉ C i}, C i.val
  have hB : IsClosed B := isClosed_iUnion_of_finite fun i => hclosed i.val
  have hxo : x ∈ Bᶜ := fun h => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact i.property hi
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hB.isOpen_compl.mem_nhds hxo)
  have hxb : x ∈ Metric.ball x ε := Metric.mem_ball_self hε
  let S := Metric.ball x ε ∩ {z | L z = L x} ∩ {z | D x < D z}
  have hS : Convex ℝ S := ((convex_ball x ε).inter (convex_hyperplane L.isLinear _)).inter
    (convex_halfSpace_gt D.isLinear _)
  have hnear (v : X) := short_step Metric.isOpen_ball hxb v
  obtain ⟨r, hr, hpin⟩ := short_step isOpen_interior hp u
  let q := p + r • u
  have hqL : L q = L x := by simp [q, hpL, huL]
  have hqD : D x < D q := by simpa [q, hpD] using mul_pos hr.1 huD
  obtain ⟨a, ha, hba⟩ := hnear (q-x)
  have hqa : x + a • (q-x) ∈ P := by
    have := hc.lineMap_mem hx (interior_subset hpin) ⟨ha.1.le, ha.2.le⟩
    simpa only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] using this
  have hA : (S ∩ P).Nonempty := by
    refine ⟨_, ⟨⟨hba, ?_⟩, ?_⟩, hqa⟩
    · change L (x+a • (q-x)) = L x
      simp [hqL]
    · change D x < D (x+a • (q-x))
      simpa using mul_pos ha.1 (sub_pos.mpr hqD)
  let w := u + ((|N u| + 1)/(N x-N p)) • (x-p)
  have hwL : L w = 0 := by simp [w, hpL, huL]
  have hwD : 0 < D w := by simpa [w, hpD] using huD
  have hwN : 0 < N w := by
    simp only [w, map_add, map_smul, smul_eq_mul, map_sub,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hNp.ne')]
    linarith [neg_le_abs (N u)]
  obtain ⟨b, hb, hbb⟩ := hnear w
  have hAc : (S ∩ Pᶜ).Nonempty := by
    refine ⟨x+b • w, ⟨⟨hbb, ?_⟩, ?_⟩, fun hmem => ?_⟩
    · change L (x+b • w) = L x
      simp [hwL]
    · change D x < D (x+b • w)
      simpa using mul_pos hb.1 hwD
    · have hbound := hN _ hmem
      have hlt : N x < N (x+b • w) := by simpa using mul_pos hb.1 hwN
      exact hlt.not_ge hbound
  obtain ⟨z, ⟨⟨hzb,hzL⟩, hzD⟩, hzp⟩ :=
    hS.isPreconnected.inter_frontier_nonempty_of_inter_compl hA hAc
  obtain ⟨f, hf⟩ := Set.mem_iUnion.mp (hcover hzp)
  exact ⟨f, by by_contra h; exact hball hzb (Set.mem_iUnion.mpr ⟨⟨f,h⟩,hf⟩), z,hf,hzL,hzD⟩

private abbrev pyramid (p : X) (C : Set X) := convexHull ℝ (insert p C)

private theorem pyramid_mem {p z : X} {C : Set X} (hc : Convex ℝ C) (hn : C.Nonempty) :
    z ∈ pyramid p C ↔ ∃ y ∈ C, z ∈ segment ℝ p y := by
  change z ∈ convexHull ℝ ({p} ∪ C) ↔ _
  rw [(convex_singleton p).convexHull_union hc (Set.singleton_nonempty _) hn, mem_convexJoin]
  simp

private theorem pyramid_full [FiniteDimensional ℝ X] (hd : Module.finrank ℝ X = 3)
    {p : X} {C : Set X} (hn : C.Nonempty) (hC : Module.finrank ℝ (affineSpan ℝ C).direction = 2)
    (hp : p ∉ affineSpan ℝ C) : (interior (pyramid p C)).Nonempty := by
  apply (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mpr
  rw [affineSpan_convexHull]
  let A := affineSpan ℝ (insert p C)
  have hne : ((affineSpan ℝ C : AffineSubspace ℝ X) : Set X).Nonempty :=
    hn.mono (subset_affineSpan ℝ _)
  have hmem : p ∈ A := mem_affineSpan ℝ (Set.mem_insert p C)
  have hlt : affineSpan ℝ C < A := (affineSpan_mono ℝ (Set.subset_insert p C)).lt_of_ne
    (fun e => hp (e.symm ▸ hmem))
  have hdim := Submodule.finrank_lt_finrank_of_lt (AffineSubspace.direction_lt_of_nonempty hlt hne)
  have htop : A.direction = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (by omega))
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p,hmem⟩).mp htop

private theorem radial_unique {C D P : Set X} (hsub : C ⊆ P) (hdsub : D ⊆ P) {p a b z : X}
    (ha : a ∈ C) (hb : b ∈ D) (f g : X →ₗ[ℝ] ℝ) (hf : ∀ y ∈ P, f y ≤ f a)
    (hg : ∀ y ∈ P, g y ≤ g b) (hfp : f p < f a) (hgp : g p < g b) (hz : z ≠ p)
    (hza : z ∈ segment ℝ p a) (hzb : z ∈ segment ℝ p b) : a = b := by
  rw [segment_eq_image_lineMap] at hza hzb
  obtain ⟨r, hr, her⟩ := hza
  obtain ⟨s, hs, hes⟩ := hzb
  have e := her.trans hes.symm
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_left_inj] at e
  have ef := congrArg f e
  have eg := congrArg g e
  simp only [map_smul, map_sub, smul_eq_mul] at ef eg
  have hrs : r = s := by
    apply le_antisymm
    · apply le_of_mul_le_mul_right _ (sub_pos.mpr hfp)
      exact ef.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right (hf _ (hdsub hb)) _) hs.1)
    · apply le_of_mul_le_mul_right _ (sub_pos.mpr hgp)
      exact eg.symm.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right (hg _ (hsub ha)) _) hr.1)
  have hs0 : s ≠ 0 := fun e => hz (by simpa [e] using hes.symm)
  rw [hrs] at e
  exact sub_left_inj.mp ((smul_right_injective X hs0) e)

private theorem support_not_span {C : Set X} {p : X} (g : StrongDual ℝ X) (c : ℝ)
    (he : ∀ z ∈ C, g z = c) (hp : g p < c) : p ∉ affineSpan ℝ C := by
  have he' : Set.EqOn g.toLinearMap.toAffineMap (AffineMap.const ℝ X c) C := he
  exact fun h => hp.ne (AffineMap.eqOn_affineSpan he' h)

/-- Let `P` be a convex set in a three-dimensional space with `p` in its interior. Let `C` and
`D` be convex subsets of `P` that miss `interior P`, each with a two-dimensional affine span,
that share the point `x` and meet inside an affine subspace of dimension at most one. Then some
continuous linear functional `N` satisfies `N p = N x`, is at most `N x` on `C`, equals `N x` on
`C ∩ D`, and is less than `N x` somewhere on `C`. -/
private theorem common_proper_support [FiniteDimensional ℝ X] (hd : Module.finrank ℝ X = 3)
    {P C D : Set X} (hP : Convex ℝ P) (hC : Convex ℝ C) (hD : Convex ℝ D)
    {p x : X} (hp : p ∈ interior P) (hx : x ∈ C ∩ D)
    (hCP : C ⊆ P) (hDP : D ⊆ P) (hbC : C ∩ interior P = ∅) (hbD : D ∩ interior P = ∅)
    (hc₂ : Module.finrank ℝ (affineSpan ℝ C).direction = 2)
    (hd₂ : Module.finrank ℝ (affineSpan ℝ D).direction = 2)
    (A : AffineSubspace ℝ X) (hA : Module.finrank ℝ A.direction ≤ 1) (hthin : C ∩ D ⊆ A) :
    ∃ N : StrongDual ℝ X, N p = N x ∧ (∀ y ∈ C, N y ≤ N x) ∧ (∀ y ∈ C ∩ D, N y = N x) ∧
      ∃ y ∈ C, N y < N x := by
  have hnC : C.Nonempty := ⟨x,hx.1⟩
  have hnD : D.Nonempty := ⟨x,hx.2⟩
  obtain ⟨f,c,hf,hfP,hfC⟩ := face_support hP hC ⟨p,hp⟩ hnC hCP hbC
  obtain ⟨g,d,hg,hgP,hgD⟩ := face_support hP hD ⟨p,hp⟩ hnD hDP hbD
  have hfp := strict_inside _ hf _ hfP hp
  have hgp := strict_inside _ hg _ hgP hp
  have hiC := pyramid_full hd hnC hc₂ (support_not_span f c hfC hfp)
  have hiD := pyramid_full hd hnD hd₂ (support_not_span g d hgD hgp)
  let B := affineSpan ℝ (insert p (A : Set X))
  have hB : B ≠ ⊤ := by
    have hdim := finrank_vectorSpan_insert_le (k := ℝ) A p
    rw [← direction_affineSpan] at hdim
    intro e
    change Module.finrank ℝ B.direction ≤ _ at hdim
    rw [e, AffineSubspace.direction_top, finrank_top] at hdim
    omega
  have hpB : p ∈ B := mem_affineSpan ℝ (Set.mem_insert p _)
  have hcB : pyramid p C ∩ pyramid p D ⊆ B := by
    rintro z ⟨h1,h2⟩
    by_cases hz : z = p
    · exact hz ▸ hpB
    obtain ⟨a, ha, hza⟩ := (pyramid_mem hC hnC).mp h1
    obtain ⟨b, hb, hzb⟩ := (pyramid_mem hD hnD).mp h2
    have hab := radial_unique hCP hDP ha hb f.toLinearMap g.toLinearMap
      (fun y hy => (hfC a ha).symm ▸ hfP y hy) (fun y hy => (hgD b hb).symm ▸ hgP y hy)
      ((hfC a ha).symm ▸ hfp) ((hgD b hb).symm ▸ hgp) hz hza hzb
    have haB : a ∈ B := mem_affineSpan ℝ (Set.mem_insert_of_mem p (hthin ⟨ha, hab.symm ▸ hb⟩))
    rw [segment_eq_image_lineMap] at hza
    obtain ⟨r,-,rfl⟩ := hza
    exact AffineMap.lineMap_mem r hpB haB
  have hdj : Disjoint (interior (pyramid p C)) (pyramid p D) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    have hzcl : z ∈ closure (interior (pyramid p D)) := by
      rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hiD]
      exact subset_closure hz'
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.mp hzcl _ isOpen_interior hz
    have hn : (interior (pyramid p C ∩ pyramid p D)).Nonempty := by
      rw [interior_inter]; exact ⟨w, hw, hw'⟩
    have cv : Convex ℝ (pyramid p C ∩ pyramid p D) :=
      (convex_convexHull ℝ _).inter (convex_convexHull ℝ _)
    have hspan := cv.interior_nonempty_iff_affineSpan_eq_top.mp hn
    exact hB (top_unique (hspan ▸ affineSpan_le.mpr hcB))
  obtain ⟨N,c₀,hN,hleft,hright⟩ := geometric_hahn_banach_of_nonempty_interior
    (convex_convexHull ℝ _) (convex_convexHull ℝ _) hdj hiC (hiD.mono interior_subset)
  have hmem (T : Set X) {q : X} (hq : q ∈ T) : q ∈ pyramid p T :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem p hq)
  have hpyr (T : Set X) : p ∈ pyramid p T := subset_convexHull ℝ _ (Set.mem_insert p T)
  have hcommon {z : X} (hz : z ∈ C ∩ D) : N z = c₀ :=
    (hleft _ (hmem C hz.1)).antisymm (hright _ (hmem D hz.2))
  have hNpc : N p = c₀ := (hleft _ (hpyr C)).antisymm (hright _ (hpyr D))
  have hle : ∀ y ∈ C, N y ≤ N x := fun y hy => (hcommon hx).symm ▸ hleft y (hmem C hy)
  refine ⟨N, hNpc.trans (hcommon hx).symm, hle,
    fun y hy => (hcommon hy).trans (hcommon hx).symm, ?_⟩
  by_contra! h
  obtain ⟨q, hq⟩ := hiC
  have hqlo : q ∈ {z | c₀ ≤ N z} := by
    apply convexHull_min (s := insert p C) _
      (convex_halfSpace_ge N.toLinearMap.isLinear c₀) (interior_subset hq)
    rintro z (rfl | hz)
    · exact hNpc.ge
    · exact hcommon hx ▸ h z hz
  exact (strict_inside _ hN _ hleft hq).not_ge hqlo

private theorem common_strict {I : Type*} (s : Finset I) {C : Set X} (hc : Convex ℝ C)
    (hn : C.Nonempty) (N : I → StrongDual ℝ X) (x : X)
    (hle : ∀ i, ∀ z ∈ C, N i z ≤ N i x) (hstrict : ∀ i, ∃ y ∈ C, N i y < N i x) :
    ∃ z ∈ C, ∀ i ∈ s, N i z < N i x := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨y,hy⟩ := hn; exact ⟨y,hy,by simp⟩
  | insert i s _ ih =>
    obtain ⟨a,ha,hs⟩ := ih
    obtain ⟨b,hb,hi⟩ := hstrict i
    refine ⟨(1/2:ℝ) • a + (1/2:ℝ) • b, hc ha hb (by norm_num) (by norm_num) (by norm_num), ?_⟩
    intro j hj
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases mem_insert.mp hj with rfl | hj
    · linarith [hle j a ha]
    · linarith [hs j hj, hle j b hb]

/-- At most two supported chords of a planar convex cell can start at a given point
without sharing an interval. The chords need not be sides of a maximal facet. -/
private theorem planar_degree_le_two {I : Type*} [Fintype I] [FiniteDimensional ℝ X]
    (L : X →ₗ[ℝ] ℝ) (hd : Module.finrank ℝ L.ker = 2) {C : Set X} (hc : Convex ℝ C)
    {x : X} (hx : x ∈ C) (hL : ∀ z ∈ C, L z = L x) (S : I → Set X)
    (hS : ∀ i, Convex ℝ (S i)) (hsub : ∀ i, S i ⊆ C) (hstart : ∀ i, x ∈ S i)
    (hn : ∀ i, ∃ z ∈ S i, z ≠ x) (hfin : ∀ i j, i ≠ j → (S i ∩ S j).Finite)
    (hs : ∀ i, ∃ N : StrongDual ℝ X, (∀ z ∈ C, N z ≤ N x) ∧ (∀ z ∈ S i, N z = N x) ∧
      ∃ z ∈ C, N z < N x) : Fintype.card I ≤ 2 := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    choose N hle he hlt using hs
    obtain ⟨p,hp,hpN⟩ := common_strict univ hc ⟨x,hx⟩ N x hle hlt
    obtain ⟨i₀⟩ := h
    have hpx : p ≠ x := fun e => (hpN i₀ (mem_univ _)).ne (congrArg _ e)
    apply supported_germs_le_two L hd C x p hpx (hL p hp) S hS hsub hstart _ _ _
    · exact fun i => ⟨N i, hpN i (mem_univ i), hle i, he i⟩
    · intro i
      obtain ⟨z,hz,hnz⟩ := hn i
      exact ⟨z,hz,hL z (hsub i hz),hnz⟩
    · exact fun i j hij => (hfin i j hij).subset Set.inter_subset_left

private theorem shared_line {V E : Type*} [Finite V] [Finite E]
    (emb : V → X) (edge : E → V × V) {C D : Set X} (hc : Convex ℝ C) (hd : Convex ℝ D)
    (hn : (C ∩ D).Nonempty) (hcov : ∀ x ∈ C, x ∈ D → (∃ v, emb v = x) ∨
      ∃ e, x ∈ segment ℝ (emb (edge e).1) (emb (edge e).2)) :
    ∃ A : AffineSubspace ℝ X, Module.finrank ℝ A.direction ≤ 1 ∧ C ∩ D ⊆ A := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite E
  let a : V ⊕ E → X := Sum.elim emb (fun e => emb (edge e).1)
  let b : V ⊕ E → X := Sum.elim emb (fun e => emb (edge e).2)
  let A (i : V ⊕ E) := line[ℝ, a i, b i]
  have hdim (i : V ⊕ E) : Module.finrank ℝ (A i).direction ≤ 1 := by
    change Module.finrank ℝ (line[ℝ, a i, b i] : AffineSubspace ℝ X).direction ≤ 1
    rw [direction_affineSpan, vectorSpan_pair]
    let d := a i -ᵥ b i
    have h : Set.finrank ℝ (↑({d} : Finset X) : Set X) ≤ ({d} : Finset X).card :=
      finrank_span_finset_le_card _
    rw [Finset.coe_singleton, Finset.card_singleton] at h
    exact h
  by_contra! h
  have hm (i : V ⊕ E) : ∃ x ∈ C ∩ D, x ∉ A i := Set.not_subset.mp (h _ (hdim i))
  obtain ⟨x, hx, hmiss⟩ := convex_avoid_spaces A univ (hc.inter hd) hn (fun i _ => hm i)
  rcases hcov x hx.1 hx.2 with ⟨v, rfl⟩ | ⟨e, he⟩
  · exact hmiss (.inl v) (mem_univ _) (left_mem_affineSpan_pair ℝ _ _)
  · rw [segment_eq_image_lineMap] at he
    obtain ⟨r, -, rfl⟩ := he
    exact hmiss (.inr e) (mem_univ _) (AffineMap.lineMap_mem_affineSpan_pair r _ _)

private theorem polygon_handshake {V E : Type*} (s : Finset V) (es : Finset E)
    (ends : E → V × V) (hmem : ∀ e ∈ es, (ends e).1 ∈ s ∧ (ends e).2 ∈ s)
    (hne : ∀ e, (ends e).1 ≠ (ends e).2)
    (hdeg : ∀ v ∈ s, haveI := Classical.decPred fun e => (ends e).1 = v ∨ (ends e).2 = v
      (es.filter (fun e => (ends e).1 = v ∨ (ends e).2 = v)).card = 2) : es.card = s.card := by
  classical
  let R e v := (ends e).1 = v ∨ (ends e).2 = v
  have row (e : E) (he : e ∈ es) : (s.filter (R e)).card = 2 := by
    have eq : s.filter (R e) = {(ends e).1, (ends e).2} := by
      ext v
      simp only [mem_filter, mem_insert, mem_singleton, R, eq_comm]
      obtain ⟨h₁,h₂⟩ := hmem e he
      aesop
    rw [eq, card_pair (hne e)]
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s := es) (t := s)
  change ∑ e ∈ es, (s.filter (R e)).card = ∑ v ∈ s, (es.filter (fun e => R e v)).card at count
  have col (v : V) (hv : v ∈ s) : (es.filter (fun e => R e v)).card = 2 := by
    refine Eq.trans ?_ (hdeg v hv)
    exact congrArg Finset.card (Finset.ext fun e => by simp [R])
  rw [sum_congr rfl row, sum_congr rfl col] at count
  simp only [sum_const, smul_eq_mul] at count
  omega

end Slices

private abbrev Space₃ := EuclideanSpace ℝ (Fin 3)
private abbrev cell {V : Type*} (emb : V → Space₃) (s : Finset V) :=
  convexHull ℝ (emb '' (s : Set V))
private abbrev chord {V : Type*} (emb : V → Space₃) (e : V × V) := segment ℝ (emb e.1) (emb e.2)

private structure Mesh (V E F : Type*) where
  emb : V → Space₃
  height : Space₃ →ₗ[ℝ] ℝ
  sep : Function.Injective (fun v => height (emb v))
  P : Set Space₃
  base : Space₃
  convex : Convex ℝ P
  inside : base ∈ interior P
  vertices : ∀ v, emb v ∈ P
  ends : E → V × V
  faces : F → Finset V
  different : ∀ e, (ends e).1 ≠ (ends e).2
  atomic : ∀ e v, emb v ∈ chord emb (ends e) → v = (ends e).1 ∨ v = (ends e).2
  edges_meet : ∀ e d, e ≠ d → ∀ x ∈ chord emb (ends e), x ∈ chord emb (ends d) → ∃ v, emb v = x
  on_edge : ∀ v, ∃ e, (ends e).1 = v ∨ (ends e).2 = v
  contained : ∀ f, cell emb (faces f) ⊆ P
  boundary : ∀ f, cell emb (faces f) ∩ interior P = ∅
  dim : ∀ f, Module.finrank ℝ (affineSpan ℝ (cell emb (faces f))).direction = 2
  cover : frontier P ⊆ ⋃ f, cell emb (faces f)
  two : ∀ e, ∃ i j, i ≠ j ∧ (ends e).1 ∈ faces i ∧ (ends e).2 ∈ faces i ∧
    chord emb (ends e) ⊆ cell emb (faces i) ∧ (ends e).1 ∈ faces j ∧ (ends e).2 ∈ faces j ∧
    chord emb (ends e) ⊆ cell emb (faces j)
  meet : ∀ f g, f ≠ g → ∀ x ∈ cell emb (faces f), x ∈ cell emb (faces g) →
    (∃ v, emb v = x) ∨ ∃ e, x ∈ chord emb (ends e)
  local_edges : ∀ f v, v ∈ faces f → ∃ a b, a ≠ b ∧
    ((ends a).1 = v ∨ (ends a).2 = v) ∧ ((ends b).1 = v ∨ (ends b).2 = v) ∧
    chord emb (ends a) ⊆ cell emb (faces f) ∧ chord emb (ends b) ⊆ cell emb (faces f)

namespace Mesh

variable {V E F : Type*} (m : Mesh V E F)

private abbrev C (f : F) := cell m.emb (m.faces f)
private abbrev S (e : E) := chord m.emb (m.ends e)
private abbrev inc (e : E) (v : V) := (m.ends e).1 = v ∨ (m.ends e).2 = v
private abbrev level (v : V) := m.height (m.emb v)

private theorem cmem {f : F} {v : V} (hv : v ∈ m.faces f) : m.emb v ∈ m.C f :=
  subset_convexHull ℝ _ (Set.mem_image_of_mem m.emb hv)

private theorem cc (f : F) : Convex ℝ (m.C f) := convex_convexHull ℝ _

private theorem cclosed (f : F) : IsClosed (m.C f) :=
  ((m.faces f).finite_toSet.image _).isClosed_convexHull ℝ

private theorem xc {e : E} {v : V} (h : m.inc e v) : m.emb v ∈ m.S e := by
  rcases h with rfl | rfl
  · exact left_mem_segment ..
  · exact right_mem_segment ..

private theorem faces_at_vertex (v : V) : ∃ f g, f ≠ g ∧ m.emb v ∈ m.C f ∧ m.emb v ∈ m.C g := by
  obtain ⟨e,he⟩ := m.on_edge v
  obtain ⟨f,g,hfg,-,-,hf,-,-,hg⟩ := m.two e
  exact ⟨f,g,hfg,hf (m.xc he),hg (m.xc he)⟩

private theorem support (f : F) {x : Space₃} (hx : x ∈ m.C f) :
    ∃ N : StrongDual ℝ Space₃, N ≠ 0 ∧ (∀ z ∈ m.P, N z ≤ N x) ∧ ∀ z ∈ m.C f, N z = N x := by
  obtain ⟨N,c,hn,hp,hf⟩ := face_support m.convex (m.cc f) ⟨_,m.inside⟩
    ⟨x,hx⟩ (m.contained f) (m.boundary f)
  exact ⟨N, hn, fun z hz => (hf _ hx).symm ▸ hp z hz, fun z hz => (hf _ hz).trans (hf _ hx).symm⟩

private theorem sep_cells [Finite V] [Finite E] {i j : F} (hij : i ≠ j) {x : Space₃}
    (hx : x ∈ m.C i ∩ m.C j) : ∃ N : StrongDual ℝ Space₃, N m.base = N x ∧
      (∀ z ∈ m.C i, N z ≤ N x) ∧ (∀ z ∈ m.C i ∩ m.C j, N z = N x) ∧ ∃ z ∈ m.C i, N z < N x := by
  obtain ⟨A,hA,hle⟩ := shared_line m.emb m.ends (m.cc i) (m.cc j) ⟨x,hx⟩ (m.meet i j hij)
  exact common_proper_support finrank_euclideanSpace_fin m.convex (m.cc i) (m.cc j) m.inside hx
    (m.contained i) (m.contained j) (m.boundary i) (m.boundary j) (m.dim i) (m.dim j) A hA hle

private theorem fin_slice [Finite V] [Finite E] (i j : F) (h : i ≠ j) (t : ℝ) :
    (m.C i ∩ m.C j ∩ {z | m.height z = t}).Finite :=
  level_face_inter_finite m.emb m.ends m.different m.height m.sep t (m.meet i j h)

private theorem chord_max [Finite V] [Finite E] [Fintype F] {a b : Space₃}
    (ha : a ∈ m.P) (hb : b ∈ m.P) (hd : m.height a ≠ m.height b) :
    haveI := Classical.decPred fun f => segment ℝ a b ⊆ m.C f
    (univ.filter (fun f => segment ℝ a b ⊆ m.C f)).card ≤ 2 := by
  classical
  have haux {x y : Space₃} (hx : x ∈ m.P) (hy : y ∈ m.P) (hxy : m.height x < m.height y) :=
    segment_faces_le_two finrank_euclideanSpace_fin m.height m.convex ⟨_, m.inside⟩ m.C m.cc
      m.contained m.boundary (fun i => (m.dim i).ge) m.fin_slice hx hy hxy
  rcases lt_or_gt_of_ne hd with h | h
  · exact haux ha hb h
  · simpa only [segment_symm ℝ b a] using haux hb ha h

/-- A nondegenerate subsegment of an edge determines its two named faces. -/
private theorem named_of_piece [Finite V] [Finite E] [Finite F] (e : E) (f : F)
    {a b : Space₃} (ha : a ∈ m.S e) (hb : b ∈ m.S e) (hab : a ≠ b)
    (hf : a ∈ m.C f) (hf' : b ∈ m.C f) : (m.ends e).1 ∈ m.faces f ∧ (m.ends e).2 ∈ m.faces f := by
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨i,j,hij,hi₁,hi₂,hi,hj₁,hj₂,hj⟩ := m.two e
  let T := univ.filter (fun g => segment ℝ a b ⊆ m.C g)
  have he : segment ℝ a b ⊆ m.S e := (convex_segment ..).segment_subset ha hb
  have hiT : i ∈ T := mem_filter.mpr ⟨mem_univ _, he.trans hi⟩
  have hjT : j ∈ T := mem_filter.mpr ⟨mem_univ _, he.trans hj⟩
  have hh : m.height a ≠ m.height b := fun h => hab
    (level_segment_subsingleton m.height _ (m.sep.ne (m.different e)) ⟨ha, h⟩ ⟨hb,rfl⟩)
  have heq : ({i,j} : Finset F) = T := eq_of_subset_of_card_le
    (insert_subset hiT (singleton_subset_iff.mpr hjT)) (by
      rw [card_pair hij]
      exact m.chord_max (m.contained f hf) (m.contained f hf') hh)
  have hm : f ∈ T := mem_filter.mpr ⟨mem_univ _, (m.cc f).segment_subset hf hf'⟩
  rw [← heq, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact ⟨hi₁,hi₂⟩
  · exact ⟨hj₁,hj₂⟩

private theorem polygon [Finite V] [Fintype E] [Finite F] (f : F) :
    haveI := Classical.decPred fun e => m.S e ⊆ m.C f
    (univ.filter (fun e => m.S e ⊆ m.C f)).card = (m.faces f).card := by
  classical
  let es := univ.filter fun e => m.S e ⊆ m.C f
  refine polygon_handshake (m.faces f) es m.ends ?_ m.different ?_
  · intro e he
    have hsub := (mem_filter.mp he).2
    exact m.named_of_piece e f (left_mem_segment ..) (right_mem_segment ..)
      (fun eq => m.sep.ne (m.different e) (congrArg m.height eq))
      (hsub (left_mem_segment ..)) (hsub (right_mem_segment ..))
  · intro v hv
    let A := es.filter fun e => m.inc e v
    obtain ⟨N,hN,hp,hcf⟩ := m.support f (m.cmem hv)
    have hdim := ker_rank_two finrank_euclideanSpace_fin N.toLinearMap
      (strict_inside N hN _ hp m.inside).ne
    have hch (i : A) := (mem_filter.mp (mem_filter.mp i.property).1).2
    have hinc (i : A) : m.inc i.val v := (mem_filter.mp i.property).2
    have hup : Fintype.card A ≤ 2 := by
      apply planar_degree_le_two N.toLinearMap hdim (m.cc f) (m.cmem hv) hcf
        (fun i : A => m.S i.val)
        (fun _ => convex_segment ..) hch (fun i => m.xc (hinc i))
      · intro i
        have hne := m.sep.ne (m.different i.val)
        rcases hinc i with he | he
        · refine ⟨_, right_mem_segment .., fun e => hne ?_⟩
          exact congrArg m.height (he ▸ e.symm)
        · refine ⟨_, left_mem_segment .., fun e => hne ?_⟩
          exact congrArg m.height (he ▸ e)
      · intro i j hij
        exact (Set.finite_range m.emb).subset
          (fun z ⟨hi,hj⟩ => m.edges_meet _ _ (mt Subtype.ext hij) z hi hj)
      · intro i
        obtain ⟨a,b,hab,-,-,ha,-,-,hb⟩ := m.two i.val
        have hg : ∃ g, f ≠ g ∧ m.S i.val ⊆ m.C g := by
          by_cases e : f = a
          · exact ⟨b,e.symm ▸ hab,hb⟩
          · exact ⟨a,e,ha⟩
        obtain ⟨g,hg,hsg⟩ := hg
        obtain ⟨M,-,hm,he,hy⟩ := m.sep_cells hg ⟨m.cmem hv,hsg (m.xc (hinc i))⟩
        exact ⟨M,hm,fun y hy => he y ⟨hch i hy,hsg hy⟩,hy⟩
    refine Eq.trans (b := A.card) ?_ ?_
    · exact congrArg Finset.card (Finset.ext fun e => by simp [A, inc])
    rw [Fintype.card_coe] at hup
    apply le_antisymm hup
    obtain ⟨a,b,hab,ha,hb,hsa,hsb⟩ := m.local_edges f v hv
    have ha' : a ∈ A := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsa⟩,ha⟩
    have hb' : b ∈ A := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsb⟩,hb⟩
    simpa only [card_pair hab] using card_le_card (insert_subset ha' (singleton_subset_iff.mpr hb'))

private theorem exposed_eq_hull (f : F) (N : StrongDual ℝ Space₃) :
    N.toExposed (m.C f) = convexHull ℝ (N.toExposed (m.C f) ∩ (m.emb '' (m.faces f : Set V))) := by
  classical
  let s := (m.faces f).image m.emb
  have e : (s : Set Space₃) = m.emb '' (m.faces f : Set V) := coe_image
  have h : N.toExposed (convexHull ℝ (s : Set Space₃)) ∈ MathlibExt.Geometry.Polytope.faces s :=
    ContinuousLinearMap.toExposed.isExposed
  simpa only [C, cell, ← e] using MathlibExt.Geometry.Polytope.eq_convexHull_inter_of_mem_faces h

/-- A vertex lying on a polygon cannot be omitted from its vertex list. A supporting line
through an omitted vertex would contain a subsegment covered by an atomic edge of the polygon. -/
private theorem listed [Finite V] [Finite E] [Finite F] {v : V} {f : F} (hx : m.emb v ∈ m.C f) :
    v ∈ m.faces f := by
  classical
  let x := m.emb v
  obtain ⟨i,j,hij,hi,hj⟩ := m.faces_at_vertex v
  obtain ⟨g,hg,hxg⟩ : ∃ g, f ≠ g ∧ x ∈ m.C g := by
    by_cases h : f = i
    · exact ⟨j, h.symm ▸ hij, hj⟩
    · exact ⟨i,h,hi⟩
  obtain ⟨N,hNp,hle,hboth,z₀,hz₀,hlt⟩ := m.sep_cells hg ⟨hx,hxg⟩
  let T := N.toExposed (m.C f)
  have hxt : x ∈ T := ⟨hx,hle⟩
  have hTN {y : Space₃} (hy : y ∈ T) : N y = N x := (hle y hy.1).antisymm (hy.2 x hx)
  have hn : (T ∩ (m.emb '' (m.faces f : Set V))).Nonempty := by
    by_contra h
    have e := m.exposed_eq_hull f N
    change T = convexHull ℝ (T ∩ _) at e
    rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at e
    exact Set.notMem_empty x (e ▸ hxt)
  obtain ⟨w,hw, a,ha,rfl⟩ := hn
  by_contra hv
  have hax : m.emb a ≠ x := fun e => hv (m.sep (congrArg m.height e) ▸ ha)
  let B := ⋃ e : {e : E // x ∉ m.S e}, m.S e.val
  have hB : IsClosed B := by
    apply isClosed_iUnion_of_finite
    intro e
    change IsClosed (segment ℝ _ _)
    rw [← convexHull_pair]
    exact (Set.Finite.insert _ (Set.finite_singleton _)).isClosed_convexHull ℝ
  let bad := B ∪ (Set.range m.emb \ {x})
  have hbad : IsClosed bad := hB.union (Set.finite_range m.emb).sdiff.isClosed
  have hxb : x ∈ badᶜ := by
    rintro (he | ⟨-, he⟩)
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
      exact i.property hi
    · exact he rfl
  obtain ⟨r,hr,hyr⟩ := short_step hbad.isOpen_compl hxb (m.emb a - x)
  let y := x + r • (m.emb a - x)
  have heq : AffineMap.lineMap x (m.emb a) r = y := by simp [y, AffineMap.lineMap_apply, add_comm]
  have hexp : IsExposed ℝ (m.C f) T := ContinuousLinearMap.toExposed.isExposed
  have hyt : y ∈ T := heq ▸ (hexp.convex (m.cc f)).lineMap_mem hxt hw ⟨hr.1.le,hr.2.le⟩
  have hyx : y ≠ x := by
    intro e
    have he : x + r • (m.emb a - x) = x + 0 := by simpa only [add_zero] using e
    exact smul_ne_zero hr.1.ne' (sub_ne_zero.mpr hax) (add_left_cancel he)
  obtain ⟨G,hG,hPG,hCG⟩ := m.support f hyt.1
  have hNy := hTN hyt
  obtain ⟨k,hyk,q,hq,hqN⟩ := face_on_side m.convex m.C m.cclosed m.cover
    (0 : Space₃ →ₗ[ℝ] ℝ) N.toLinearMap G.toLinearMap
    (p := m.base) (x := y) (u := x-z₀) m.inside (m.contained f hyt.1) rfl (hNp.trans hNy.symm) rfl
    (show 0 < N (x-z₀) by rw [map_sub]; exact sub_pos.mpr hlt) hPG
    (strict_inside G hG _ hPG m.inside)
  obtain ⟨-, hqN⟩ := hqN
  have hfk : f ≠ k := by rintro rfl; exact hqN.not_ge (hNy.symm ▸ hle _ hq)
  rcases m.meet f k hfk y hyt.1 hyk with h | ⟨e,he⟩
  · exact hyr (Or.inr ⟨h,hyx⟩)
  · have hxe : x ∈ m.S e := by by_contra hn; exact hyr (Or.inl (Set.mem_iUnion.mpr ⟨⟨e,hn⟩,he⟩))
    have hnames := m.named_of_piece e f hxe he hyx.symm hx hyt.1
    rcases m.atomic e v hxe with a | b
    · exact hv (a.symm ▸ hnames.1)
    · exact hv (b.symm ▸ hnames.2)

private theorem height_injective_on_exposed {f : F} {x : Space₃} (hx : x ∈ m.C f)
    (N : StrongDual ℝ Space₃) (hle : ∀ z ∈ m.C f, N z ≤ N x) (hlo : ∃ y ∈ m.C f, N y < N x) :
    Set.InjOn m.height (N.toExposed (m.C f)) := by
  let T := N.toExposed (m.C f)
  have hxt : x ∈ T := ⟨hx, hle⟩
  have hN {z : Space₃} (hz : z ∈ T) : N z = N x := (hle z hz.1).antisymm (hz.2 x hx)
  have hTC : T ⊆ m.C f := fun _ hz => hz.1
  obtain ⟨w,hw,hwN⟩ := hlo
  have hlt : affineSpan ℝ T < affineSpan ℝ (m.C f) := (affineSpan_mono ℝ hTC).lt_of_ne
    (fun e => support_not_span N (N x) (fun _ hz => hN hz) hwN (e.symm ▸ mem_affineSpan ℝ hw))
  have hdim := Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty hlt ⟨x,mem_affineSpan ℝ hxt⟩)
  rw [m.dim] at hdim
  intro a ha b hb he
  by_contra hab
  have hline : line[ℝ,a,b] = affineSpan ℝ T := by
    apply (affineSpan_pair_le_of_mem_of_mem
      (mem_affineSpan ℝ ha) (mem_affineSpan ℝ hb)).eq_of_not_lt
    intro hs
    have hg := Submodule.finrank_lt_finrank_of_lt
      (AffineSubspace.direction_lt_of_nonempty hs ⟨a,left_mem_affineSpan_pair _ _ _⟩)
    have h₁ : Module.finrank ℝ (line[ℝ,a,b] : AffineSubspace ℝ Space₃).direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair]
      exact finrank_span_singleton (vsub_ne_zero.mpr hab)
    change Module.finrank ℝ (line[ℝ,a,b] : AffineSubspace ℝ Space₃).direction <
      Module.finrank ℝ (affineSpan ℝ T).direction at hg
    omega
  have hconst : ∀ z ∈ T, m.height z = m.height a := by
    intro z hz
    have hpair : Set.EqOn m.height.toAffineMap (AffineMap.const ℝ Space₃ (m.height a)) {a,b} := by
      rintro z (rfl | hz)
      · rfl
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact he.symm
    exact AffineMap.eqOn_affineSpan hpair (hline.symm ▸ mem_affineSpan ℝ hz)
  have hs : (T ∩ (m.emb '' (m.faces f : Set V))).Subsingleton := by
    rintro _ ⟨hz, v, -, rfl⟩ _ ⟨hz', u, -, rfl⟩
    exact congrArg m.emb (m.sep ((hconst _ hz).trans (hconst _ hz').symm))
  have hts : T.Subsingleton := by
    change (N.toExposed (m.C f)).Subsingleton
    rw [m.exposed_eq_hull f N, (hs.convex (𝕜 := ℝ)).convexHull_eq]
    exact hs
  exact hab (hts ha hb)

private theorem middle_of_ray [Finite V] [Finite E] [Finite F] {f : F} {v : V} {z : Space₃}
    (hx : m.emb v ∈ m.C f) (hz : z ∈ m.C f) (he : m.height z = m.level v) (hne : z ≠ m.emb v) :
    Middle m.level (m.faces f) v := by
  classical
  let s := (m.faces f).image m.emb
  have hcoe : (s : Set Space₃) = m.emb '' (m.faces f : Set V) := coe_image
  have hc : m.C f = convexHull ℝ (s : Set Space₃) := by rw [hcoe]
  have pos (G : StrongDual ℝ Space₃) (hinj : Function.Injective (fun u => G (m.emb u)))
      (hG : G z = G (m.emb v)) : ∃ w ∈ m.faces f, G (m.emb v) < G (m.emb w) := by
    by_contra! h
    have hi : Set.InjOn G (s : Set Space₃) := by
      rintro _ ha _ hb he
      obtain ⟨i, -, rfl⟩ := mem_image.mp ha
      obtain ⟨j, -, rfl⟩ := mem_image.mp hb
      exact congrArg m.emb (hinj he)
    have hs := maximum_slice_subsingleton s G (G (m.emb v)) hi (by
      intro a ha; obtain ⟨w,hw,rfl⟩ := mem_image.mp ha; exact h w hw)
    exact hne (hs ⟨hc ▸ hz,hG⟩ ⟨hc ▸ hx,rfl⟩)
  let G := m.height.toContinuousLinearMap
  obtain ⟨u,hu,hl⟩ := pos (-G) (fun i j h => m.sep (neg_injective h)) (congrArg Neg.neg he)
  exact ⟨m.listed hx, ⟨u, hu, neg_lt_neg_iff.mp hl⟩, pos G m.sep he⟩

private theorem middle_two [Fintype V] [Finite E] [Finite F] (v : V) (hv : Middle m.level univ v) :
    ∃ f g, f ≠ g ∧ Middle m.level (m.faces f) v ∧ Middle m.level (m.faces g) v ∧
      ∀ k, Middle m.level (m.faces k) v → k = f ∨ k = g := by
  classical
  let _ := Fintype.ofFinite F
  let x := m.emb v
  obtain ⟨a,-,ha⟩ := hv.2.1
  obtain ⟨b,-,hb⟩ := hv.2.2
  obtain ⟨p,hp,hpL⟩ := between_interior_level m.height m.convex ⟨_,m.inside⟩
    (m.vertices a) (m.vertices b) ha hb
  obtain ⟨i,j,hij,hxi,hxj⟩ := m.faces_at_vertex v
  obtain ⟨N,hN,hPN,hCN⟩ := m.support i hxi
  have hNp : N p < N x := strict_inside N hN _ hPN hp
  have hd := ker_rank_two finrank_euclideanSpace_fin m.height (ha.trans hb).ne
  let p' : m.height.ker := ⟨p-x, by
    change m.height (p-x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hpL⟩
  have hp' : p' ≠ 0 := fun e => hNp.ne (congrArg N (sub_eq_zero.mp (congrArg Subtype.val e)))
  obtain ⟨D₀, hD₀⟩ := transverse_coordinate hd hp'
  obtain ⟨D, hD⟩ := LinearMap.exists_extend D₀
  have hres (w : m.height.ker) : D w = D₀ w := LinearMap.congr_fun hD w
  have hpD : D p = D x := by
    apply sub_eq_zero.mp; rw [← map_sub]; change D p'.val = 0
    rw [hres, hD₀]; exact ⟨1,one_smul _ _⟩
  obtain ⟨u,hu⟩ : ∃ u : m.height.ker, 0 < D₀ u := by
    by_contra! h
    have hz (w : m.height.ker) : D₀ w = 0 := (h w).antisymm (by simpa using h (-w))
    have ht : (ℝ ∙ p') = ⊤ := top_unique fun w _ =>
      Submodule.mem_span_singleton.mpr ((hD₀ w).mp (hz w))
    have h₁ : Module.finrank ℝ (ℝ ∙ p') = 1 := finrank_span_singleton hp'
    rw [ht,finrank_top,hd] at h₁
    contradiction
  have huD : 0 < D u := (hres u).symm ▸ hu
  obtain ⟨f,hfx,y,hyf,hyL,hyD⟩ := face_on_side m.convex m.C m.cclosed m.cover
    m.height D N.toLinearMap
    hp (m.vertices v) hpL hpD u.property huD hPN hNp
  obtain ⟨g,hgx,z,hzg,hzL,hzD'⟩ := face_on_side m.convex m.C m.cclosed m.cover
    m.height (-D) N.toLinearMap
    hp (m.vertices v) hpL (congrArg Neg.neg hpD) (u := -(u : Space₃)) (by simp)
    (by change 0 < -(D (-(u : Space₃))); simpa using huD) hPN hNp
  have hzD : D z < D x := neg_lt_neg_iff.mp hzD'
  have hyNe : y ≠ x := fun e => hyD.ne (congrArg D e.symm)
  have hzNe : z ≠ x := fun e => hzD.ne (congrArg D e)
  have hfg : f ≠ g := by
    rintro rfl
    obtain ⟨k,hfk,hxk⟩ : ∃ k, f ≠ k ∧ x ∈ m.C k := by
      by_cases e : f = i
      · exact ⟨j,e.symm ▸ hij,hxj⟩
      · exact ⟨i,e,hxi⟩
    obtain ⟨M,-,hM,-,hlo⟩ := m.sep_cells hfk ⟨hfx,hxk⟩
    let T := M.toExposed (m.C f)
    have hxT : x ∈ T := ⟨hfx,hM⟩
    have hinj := m.height_injective_on_exposed hfx M hM hlo
    have hstrict {w : Space₃} (hw : w ∈ m.C f)
        (hL : m.height w = m.height x) (hn : w ≠ x) : M w < M x :=
      (hM w hw).lt_of_ne fun e => hn (hinj ⟨hw,fun t ht => e.symm ▸ hM t ht⟩ hxT hL)
    obtain ⟨q,hq,hqD⟩ := crossing_point D hzD hyD
    have hqC := (m.cc f).openSegment_subset hzg hyf hq
    have hqM : M q < M x := (convex_halfSpace_lt M.toLinearMap.isLinear (M x)).openSegment_subset
      (hstrict hzg hzL hzNe) (hstrict hyf hyL hyNe) hq
    have hqL : m.height q = m.height x :=
      (convex_hyperplane m.height.isLinear (m.height x)).openSegment_subset hzL hyL hq
    let w : m.height.ker := ⟨q-x, by change m.height (q-x) = 0; rw [map_sub,hqL,sub_self]⟩
    have hzero : D₀ w = 0 := by rw [← hres]; change D (q-x) = 0; rw [map_sub,hqD,sub_self]
    obtain ⟨r,hr⟩ := (hD₀ w).mp hzero
    have he : r • (p-x) = q-x := congrArg Subtype.val hr
    obtain ⟨K,hK,hPK,hCK⟩ := m.support f hfx
    have hKp : K p < K x := strict_inside K hK _ hPK hp
    have hKr := congrArg K he
    have hqxK : K q = K x := hCK _ hqC
    simp only [map_smul, map_sub, smul_eq_mul, hqxK, sub_self] at hKr
    have hr0 := (mul_eq_zero.mp hKr).resolve_right (sub_ne_zero.mpr hKp.ne)
    have hqx : q = x := sub_eq_zero.mp (by simpa [hr0] using he.symm)
    exact hqM.ne (congrArg M hqx)
  have hfm := m.middle_of_ray hfx hyf hyL hyNe
  have hgm := m.middle_of_ray hgx hzg hzL hzNe
  have hcard := middle_faces_le_two finrank_euclideanSpace_fin m.emb m.height m.faces
    m.convex ⟨_,m.inside⟩ m.vertices m.C m.cc m.contained (fun _ _ hv => m.cmem hv)
    m.boundary (fun i => (m.dim i).ge) m.fin_slice v hv
  let B := univ.filter (fun f => Middle m.level (m.faces f) v)
  have hfB : f ∈ B := mem_filter.mpr ⟨mem_univ _,hfm⟩
  have hgB : g ∈ B := mem_filter.mpr ⟨mem_univ _,hgm⟩
  have he : ({f,g} : Finset F) = B := eq_of_subset_of_card_le
    (insert_subset hfB (singleton_subset_iff.mpr hgB)) (by rw [card_pair hfg]; exact hcard)
  refine ⟨f,g,hfg,hfm,hgm,fun k hk => ?_⟩
  have hkB : k ∈ B := mem_filter.mpr ⟨mem_univ _,hk⟩
  rwa [← he,mem_insert,mem_singleton] at hkB

end Mesh

@[expose] public section

-- Edge containment follows from convexity of P and membership of both endpoints in P.
-- The count uses neither the separate duplicate-endpoint and edge-completeness assumptions
-- nor incomparability of the listed face vertex sets; all four are kept to match the frozen
-- wanted statement.
set_option linter.unusedVariables false in
/-- **Euler's polyhedron formula.** Let $V$, $E$ and $F$ be finite sets, let
$\iota : V \to \mathbb{R}^3$ be an injective map into Euclidean space, and let
$P = \operatorname{conv} \iota(V)$ be the convex hull of its image; assume $P$ has nonempty
interior $\operatorname{int} P$, and write $\partial P$ for its frontier. Each edge $e \in E$ has an
ordered pair of endpoints $(s(e), t(e)) \in V \times V$, with segment
$[e] = [\iota(s(e)), \iota(t(e))]$; each face $f \in F$ has a finite vertex set $V_f \subseteq V$,
with cell $C_f = \operatorname{conv} \iota(V_f)$. Say that the segment between vertices
$u, w \in V$ lies in the face $f$ when $u, w \in V_f$ and $[\iota(u), \iota(w)] \subseteq C_f$, and
that it lies in exactly two faces when it lies in two distinct faces $f_1, f_2$ and every face it
lies in is $f_1$ or $f_2$. Assume the following. For every edge $e$: $[e] \subseteq P$;
$s(e) \ne t(e)$; if $\iota(v) \in [e]$ for a vertex $v$, then $v = s(e)$ or $v = t(e)$; and the
segment between $s(e)$ and $t(e)$ lies in exactly two faces. Distinct edges $e_1, e_2$ never have
the same endpoints, in the same or in the reverse order, and every common point of $[e_1]$ and
$[e_2]$ is $\iota(v)$ for a vertex $v$ that is an endpoint of both. Every vertex is an endpoint of
some edge. For every face $f$: $C_f \subseteq P$; $V_f$ has at least $3$ elements;
$C_f \cap \operatorname{int} P = \emptyset$; the affine span of $C_f$ has dimension $2$; and every
$v \in V_f$ is an endpoint of two distinct edges whose segments are contained in $C_f$. For
distinct faces $f_1, f_2$, $V_{f_1} \not\subseteq V_{f_2}$, and every point of
$C_{f_1} \cap C_{f_2}$ is $\iota(v)$ for some vertex $v$ or lies on $[e]$ for some edge $e$. The
cells cover the frontier: $\partial P \subseteq \bigcup_{f \in F} C_f$. Finally, if $v_1 \ne v_2$
are vertices such that $[\iota(v_1), \iota(v_2)] \subseteq P$, this segment is disjoint from
$\operatorname{int} P$, it contains $\iota(v)$ only for $v \in \{v_1, v_2\}$, and it lies in
exactly two faces, then some edge has endpoints $(v_1, v_2)$ or $(v_2, v_1)$. Then
$|V| - |E| + |F| = 2$.

The vertex set may contain points that are not extreme points of $P$, such as subdivision
vertices on an edge or inside a face of the polyhedron, and the faces may subdivide a face of $P$
(for example by a diagonal); the statement concerns this cellulation, and $E$ and $F$ need not be
the edges and facets of $P$.

Source: https://en.wikipedia.org/wiki/Euler_characteristic. -/
theorem euler_polyhedron_formula
    {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
    (P : Set (EuclideanSpace Real (Fin 3)))
    (emb : V → EuclideanSpace Real (Fin 3))
    (hemb : Function.Injective emb)
    (hP : P = convexHull Real (Set.range emb))
    (hinterior : (interior P).Nonempty)
    (edgeEndpoints : E → V × V)
    (hEdge : ∀ e, segment Real (emb (edgeEndpoints e).1) (emb (edgeEndpoints e).2) ⊆ P)
    (hEdge_ne : ∀ e, (edgeEndpoints e).1 ≠ (edgeEndpoints e).2)
    (hEdge_atomic : ∀ (e : E) (v : V),
      emb v ∈ segment Real (emb (edgeEndpoints e).1) (emb (edgeEndpoints e).2) →
      v = (edgeEndpoints e).1 ∨ v = (edgeEndpoints e).2)
    (hEdge_inter : ∀ e₁ e₂, e₁ ≠ e₂ → ∀ x,
      x ∈ segment Real (emb (edgeEndpoints e₁).1) (emb (edgeEndpoints e₁).2) →
      x ∈ segment Real (emb (edgeEndpoints e₂).1) (emb (edgeEndpoints e₂).2) →
      ∃ v : V, emb v = x ∧
        (v = (edgeEndpoints e₁).1 ∨ v = (edgeEndpoints e₁).2) ∧
        (v = (edgeEndpoints e₂).1 ∨ v = (edgeEndpoints e₂).2))
    (faceVertices : F → Finset V)
    (hFace : ∀ f, convexHull Real (emb '' ↑(faceVertices f)) ⊆ P)
    (hFace_card : ∀ f, 3 ≤ (faceVertices f).card)
    (hVert_edge : ∀ v, ∃ e, (edgeEndpoints e).1 = v ∨ (edgeEndpoints e).2 = v)
    (hFace_bdry : ∀ f, convexHull Real (emb '' ↑(faceVertices f)) ∩ interior P = ∅)
    (hFace_dim : ∀ f, Module.finrank Real
      (affineSpan Real (convexHull Real (emb '' ↑(faceVertices f)))).direction = 2)
    (hFace_cover : frontier P ⊆
      Set.iUnion (fun f => convexHull Real (emb '' ↑(faceVertices f))))
    (hEdge_two_faces : ∀ e, ∃ f₁ f₂, f₁ ≠ f₂ ∧
      (edgeEndpoints e).1 ∈ faceVertices f₁ ∧
      (edgeEndpoints e).2 ∈ faceVertices f₁ ∧
      segment Real (emb (edgeEndpoints e).1) (emb (edgeEndpoints e).2) ⊆
        convexHull Real (emb '' ↑(faceVertices f₁)) ∧
      (edgeEndpoints e).1 ∈ faceVertices f₂ ∧
      (edgeEndpoints e).2 ∈ faceVertices f₂ ∧
      segment Real (emb (edgeEndpoints e).1) (emb (edgeEndpoints e).2) ⊆
        convexHull Real (emb '' ↑(faceVertices f₂)) ∧
      ∀ f, ((edgeEndpoints e).1 ∈ faceVertices f ∧
        (edgeEndpoints e).2 ∈ faceVertices f ∧
        segment Real (emb (edgeEndpoints e).1) (emb (edgeEndpoints e).2) ⊆
          convexHull Real (emb '' ↑(faceVertices f))) → f = f₁ ∨ f = f₂)
    (hEdge_no_rev : ∀ e₁ e₂, (edgeEndpoints e₁ = edgeEndpoints e₂ ∨
      ((edgeEndpoints e₁).1 = (edgeEndpoints e₂).2 ∧
       (edgeEndpoints e₁).2 = (edgeEndpoints e₂).1)) → e₁ = e₂)
    (hEdge_complete : ∀ v₁ v₂ : V, v₁ ≠ v₂ →
      segment Real (emb v₁) (emb v₂) ⊆ P →
      segment Real (emb v₁) (emb v₂) ∩ interior P = ∅ →
      (∀ v : V, emb v ∈ segment Real (emb v₁) (emb v₂) → v = v₁ ∨ v = v₂) →
      (∃ f₁ f₂ : F,
        f₁ ≠ f₂ ∧ v₁ ∈ faceVertices f₁ ∧ v₂ ∈ faceVertices f₁ ∧
        segment Real (emb v₁) (emb v₂) ⊆
          convexHull Real (emb '' ↑(faceVertices f₁)) ∧
        v₁ ∈ faceVertices f₂ ∧ v₂ ∈ faceVertices f₂ ∧
        segment Real (emb v₁) (emb v₂) ⊆
          convexHull Real (emb '' ↑(faceVertices f₂)) ∧
        ∀ f : F, (v₁ ∈ faceVertices f ∧ v₂ ∈ faceVertices f ∧
          segment Real (emb v₁) (emb v₂) ⊆
            convexHull Real (emb '' ↑(faceVertices f))) → f = f₁ ∨ f = f₂) →
      ∃ e : E, edgeEndpoints e = (v₁, v₂) ∨ edgeEndpoints e = (v₂, v₁))
    (hFace_incomparable :
      ∀ f₁ f₂, f₁ ≠ f₂ → ¬ (faceVertices f₁ ⊆ faceVertices f₂))
    (hFace_inter : ∀ f₁ f₂, f₁ ≠ f₂ → ∀ x,
      x ∈ convexHull Real (emb '' ↑(faceVertices f₁)) →
      x ∈ convexHull Real (emb '' ↑(faceVertices f₂)) →
      (∃ v, emb v = x) ∨
        (∃ e, x ∈ segment Real (emb (edgeEndpoints e).1) (emb (edgeEndpoints e).2)))
    (hFace_boundary : ∀ f, ∀ v ∈ faceVertices f, ∃ e₁ e₂, e₁ ≠ e₂ ∧
      ((edgeEndpoints e₁).1 = v ∨ (edgeEndpoints e₁).2 = v) ∧
      ((edgeEndpoints e₂).1 = v ∨ (edgeEndpoints e₂).2 = v) ∧
      segment Real (emb (edgeEndpoints e₁).1) (emb (edgeEndpoints e₁).2) ⊆
        convexHull Real (emb '' ↑(faceVertices f)) ∧
      segment Real (emb (edgeEndpoints e₂).1) (emb (edgeEndpoints e₂).2) ⊆
        convexHull Real (emb '' ↑(faceVertices f)))
    : (Fintype.card V : Int) - (Fintype.card E : Int) + (Fintype.card F : Int) = 2 := by
  classical
  obtain ⟨L, hL⟩ := separatingHeight emb hemb
  obtain ⟨p, hp⟩ := hinterior
  let m : Mesh V E F := {
    emb := emb, height := L, sep := hL, P := P, base := p, convex := hP ▸ convex_convexHull ℝ _,
    inside := hp, vertices := fun v => hP ▸ subset_convexHull ℝ _ (Set.mem_range_self v),
    ends := edgeEndpoints, faces := faceVertices, different := hEdge_ne, atomic := hEdge_atomic,
    edges_meet := fun e d h x he hd => by
      obtain ⟨v, hv, -⟩ := hEdge_inter e d h x he hd
      exact ⟨v, hv⟩,
    on_edge := hVert_edge, contained := hFace, boundary := hFace_bdry, dim := hFace_dim,
    cover := hFace_cover, meet := hFace_inter, local_edges := hFace_boundary,
    two := fun e => by
      obtain ⟨f,g,hfg,h₁,h₂,h₃,h₄,h₅,h₆,-⟩ := hEdge_two_faces e
      exact ⟨f,g,hfg,h₁,h₂,h₃,h₄,h₅,h₆⟩ }
  have hn : (Set.range emb).Nonempty := by
    by_contra h
    rw [hP, Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty, interior_empty] at hp
    exact hp
  obtain ⟨_,v,rfl⟩ := hn
  obtain ⟨e,-⟩ := hVert_edge v
  have hcard : 2 ≤ Fintype.card V := by
    simpa only [card_pair (hEdge_ne e), card_univ] using
      (card_le_card (subset_univ ({(edgeEndpoints e).1, (edgeEndpoints e).2} : Finset V)))
  refine euler_of_middle_counts m.level m.sep m.faces (fun e f => m.S e ⊆ m.C f) hcard
    (fun f => (by decide : 2 ≤ 3).trans (hFace_card f)) ?_ m.polygon m.middle_two
  intro e
  obtain ⟨f,g,hfg,-,-,hf,-,-,hg,hu⟩ := hEdge_two_faces e
  refine ⟨f,g,hfg,hf,hg,fun k hk => ?_⟩
  have hnames := m.named_of_piece e k (left_mem_segment ..) (right_mem_segment ..)
    (hemb.ne (hEdge_ne e)) (hk (left_mem_segment ..)) (hk (right_mem_segment ..))
  exact hu k ⟨hnames.1, hnames.2, hk⟩

end

end MetaMathlibExt
