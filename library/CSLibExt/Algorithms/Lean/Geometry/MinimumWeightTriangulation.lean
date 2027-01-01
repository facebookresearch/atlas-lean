/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Geometry.DelaunayExists
public import MathlibExt.Geometry.SteinerRatio
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Data.Finset.Sym

/-!
# Minimum-weight triangulations of a planar point set

We use the point-set triangulations of the Delaunay development. Their incidence
conditions follow from the common-face rule. The objective counts all sides,
including boundary sides, with a single contribution for each unordered pair.
-/

@[expose] public section

open MathlibExt.Geometry.SteinerRatio
noncomputable section
namespace Cslib.Algorithms.Lean.Geometry.MinimumWeightTriangulation

local notation "Pt" => ℝ × ℝ
local notation "Tri" => Pt × Pt × Pt

/-- The unordered vertices of a triple of planar points. -/
def vertices (t : Tri) : Finset Pt := {t.1, t.2.1, t.2.2}

private lemma mem_vertices {t : Tri} {p : Pt} :
    p ∈ vertices t ↔ p = t.1 ∨ p = t.2.1 ∨ p = t.2.2 := by simp [vertices]

/-- The nonzero signed area required by `isTriangulation` excludes collinear triples. -/
theorem not_collinear {t : Tri} (ht : planarTurn t.1 t.2.1 t.2.2 ≠ 0) :
    ¬ Collinear ℝ (vertices t : Set Pt) := by
  rintro h
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show t.1 ∈ (vertices t : Set Pt) by
    simp [vertices])).mp h
  obtain ⟨r, hr⟩ := hv t.2.1 (by simp [vertices])
  obtain ⟨s, hs⟩ := hv t.2.2 (by simp [vertices])
  apply ht
  rcases t with ⟨a,b,c⟩
  change b = r • v + a at hr
  change c = s • v + a at hs
  simp [planarTurn, Matrix.det_fin_two_of, hr, hs]
  ring

private lemma vertex_on_side {t : Tri} (ht : planarTurn t.1 t.2.1 t.2.2 ≠ 0)
    {a b x : Pt} (ha : a ∈ vertices t) (hb : b ∈ vertices t) (hab : a ≠ b)
    (hx : x ∈ vertices t) (hs : x ∈ segment ℝ a b) : x = a ∨ x = b := by
  by_contra! h
  have sub : ({a, x, b} : Finset Pt) ⊆ vertices t := by
    simp [Finset.insert_subset_iff, ha, hx, hb]
  have he : ({a, x, b} : Finset Pt) = vertices t := by
    apply Finset.eq_of_subset_of_card_le sub
    have hc : (vertices t).card ≤ 3 := Finset.card_le_three
    simpa [Ne.symm h.1, h.2, hab] using hc
  apply not_collinear ht
  rw [← he]
  simpa using (mem_segment_iff_wbtw.mp hs).collinear

private lemma empty_segment_interior (a b : Pt) : interior (segment ℝ a b) = ∅ := by
  rw [← convexHull_pair, ← Set.not_nonempty_iff_eq_empty,
    interior_convexHull_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ (by simp)]
  intro h
  have hc := collinear_iff_finrank_le_one.mp (collinear_pair ℝ a b)
  rw [h, finrank_top, Module.finrank_prod] at hc
  norm_num at hc

/-- The closed triangle is the convex hull of its vertex finset, by the definition
of `filledTriangle`. -/
theorem filledTriangle_eq_hull (t : Tri) :
    filledTriangle t.1 t.2.1 t.2.2 = convexHull ℝ (vertices t : Set Pt) := by
  simp [vertices, filledTriangle]

/-- The filled triangle is closed by `Set.Finite.isClosed_convexHull`. -/
theorem isClosed_filledTriangle (t : Tri) : IsClosed (filledTriangle t.1 t.2.1 t.2.2) := by
  rw [filledTriangle_eq_hull]
  exact (vertices t).finite_toSet.isClosed_convexHull ℝ

private lemma vertex_mem {t : Tri} {p : Pt} (hp : p ∈ vertices t) :
    p ∈ filledTriangle t.1 t.2.1 t.2.2 := by
  rw [filledTriangle_eq_hull]
  exact subset_convexHull ℝ _ hp

private lemma edge_iff {t : Tri} (hd : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    {p q : Pt} : isTriangleEdge t.1 t.2.1 t.2.2 p q ↔
      p ∈ vertices t ∧ q ∈ vertices t ∧ p ≠ q := by
  simp only [isTriangleEdge, mem_vertices]
  grind

private lemma edge_subset {t : Tri} {p q : Pt} (hp : p ∈ vertices t) (hq : q ∈ vertices t) :
    segment ℝ p q ⊆ filledTriangle t.1 t.2.1 t.2.2 := by
  rw [filledTriangle_eq_hull]
  exact (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq)

/-- The intersection of the two filled triangles is the convex hull of at most
two common vertices. -/
def MeetInFace (t u : Tri) : Prop :=
  (vertices t ∩ vertices u).card ≤ 2 ∧
    filledTriangle t.1 t.2.1 t.2.2 ∩ filledTriangle u.1 u.2.1 u.2.2 =
      convexHull ℝ (↑(vertices t ∩ vertices u : Finset Pt) : Set Pt)

/-- Triangles meeting in a face are disjoint or meet in a common vertex or an
entire segment joining two distinct common vertices. -/
theorem MeetInFace.cases {t u : Tri} (h : MeetInFace t u) :
    let F := filledTriangle t.1 t.2.1 t.2.2 ∩ filledTriangle u.1 u.2.1 u.2.2
    F = ∅ ∨ (∃ p ∈ vertices t ∩ vertices u, F = {p}) ∨
      ∃ p ∈ vertices t ∩ vertices u, ∃ q ∈ vertices t ∩ vertices u, p ≠ q ∧ F = segment ℝ p q := by
  intro F
  obtain ⟨hc, he⟩ := h
  generalize hI : vertices t ∩ vertices u = I at *
  interval_cases hn : I.card
  · left
    rw [Finset.card_eq_zero.mp hn] at he
    simpa [F] using he
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hn
    exact Or.inr (Or.inl ⟨p, by simp, by simpa [F] using he⟩)
  · obtain ⟨p, q, hne, rfl⟩ := Finset.card_eq_two.mp hn
    exact Or.inr (Or.inr ⟨p, by simp, q, by simp, hne, by simpa [F, convexHull_pair] using he⟩)

variable {S : Finset Pt} {T : Finset Tri}

private lemma meet_of_triangulation (h : isTriangulation S T) {t u : Tri}
    (ht : t ∈ T) (hu : u ∈ T) (hne : t ≠ u) : MeetInFace t u := by
  obtain ⟨hv, _, hd, _, _, _, hm, hs⟩ := h
  have common (x : Pt) (hx : x ∈ vertices t ∩ vertices u) :
      x ∈ filledTriangle t.1 t.2.1 t.2.2 ∩ filledTriangle u.1 u.2.1 u.2.2 := by
    obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hx
    exact ⟨vertex_mem hl, vertex_mem hr⟩
  have distinct (v : Tri) (h : v ∈ T) :=
    And.intro (hd v h).1 (And.intro (hd v h).2.1 (hd v h).2.2.1)
  rcases hm t ht u hu hne with h | ⟨x, h, ht', hu'⟩ | ⟨a, b, ht', hu', h⟩
  · have he : vertices t ∩ vertices u = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      exact Set.disjoint_left.mp h (common x hx).1 (common x hx).2
    simp [MeetInFace, he, Set.disjoint_iff_inter_eq_empty.mp h]
  · have he : vertices t ∩ vertices u = {x} := by
      ext y
      rw [Finset.mem_singleton]
      constructor
      · intro hy
        exact Set.mem_singleton_iff.mp (h ▸ common y hy)
      · rintro rfl
        exact Finset.mem_inter.mpr ⟨mem_vertices.mpr ht', mem_vertices.mpr hu'⟩
    simp [MeetInFace, he, h]
  · obtain ⟨at', bt, hab⟩ := (edge_iff (distinct t ht)).mp ht'
    obtain ⟨au, bu, _⟩ := (edge_iff (distinct u hu)).mp hu'
    have he : vertices t ∩ vertices u = {a, b} := by
      ext y
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hy
        have hyS : y ∈ S := by
          rcases mem_vertices.mp (Finset.mem_inter.mp hy).1 with rfl | rfl | rfl
          · exact (hv t ht).1
          · exact (hv t ht).2.1
          · exact (hv t ht).2.2
        exact hs t ht a b ht' y hyS (h ▸ common y hy)
      · rintro (rfl | rfl)
        · exact Finset.mem_inter.mpr ⟨at', au⟩
        · exact Finset.mem_inter.mpr ⟨bt, bu⟩
    simp [MeetInFace, he, hab, h, convexHull_pair]

/-- The point-set predicate `isTriangulation` amounts to nondegenerate triples,
exact coverage of the sites and their convex hull, and intersections in common
faces. No empty-circle or general-position condition is required. -/
theorem isTriangulation_iff :
    isTriangulation S T ↔
      T.biUnion vertices = S ∧
      (∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        planarTurn t.1 t.2.1 t.2.2 ≠ 0) ∧
      (⋃ t ∈ T, filledTriangle t.1 t.2.1 t.2.2) = convexHull ℝ (S : Set Pt) ∧
      ∀ t ∈ T, ∀ u ∈ T, t ≠ u → MeetInFace t u := by
  have sites : T.biUnion vertices = S ↔
      (∀ t ∈ T, t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S) ∧
      (∀ p ∈ S, ∃ t ∈ T, p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) := by
    rw [Finset.Subset.antisymm_iff]
    simp only [Finset.subset_iff, Finset.mem_biUnion, mem_vertices]
    grind
  rw [sites]
  constructor
  · intro h
    refine ⟨⟨h.1, h.2.1⟩, h.2.2.1, ?_, fun _ ht _ hu => meet_of_triangulation h ht hu⟩
    ext p
    simpa only [Set.mem_iUnion, exists_prop] using (h.2.2.2.1 p).symm
  rintro ⟨⟨hv, hs⟩, hd, hc, hm⟩
  have turn (t : Tri) (ht : t ∈ T) := (hd t ht).2.2.2
  have distinct (t : Tri) (ht : t ∈ T) :=
    And.intro (hd t ht).1 (And.intro (hd t ht).2.1 (hd t ht).2.2.1)
  have site (t : Tri) (ht : t ∈ T) (x : Pt) (hx : x ∈ S)
      (hf : x ∈ filledTriangle t.1 t.2.1 t.2.2) : x ∈ vertices t := by
    obtain ⟨u, hu, h⟩ := hs x hx
    have hx' := (mem_vertices (t := u)).mpr h
    by_cases e : t = u
    · exact e.symm ▸ hx'
    have hy : x ∈ filledTriangle t.1 t.2.1 t.2.2 ∩ filledTriangle u.1 u.2.1 u.2.2 :=
      ⟨hf, vertex_mem hx'⟩
    rcases (hm t ht u hu e).cases with he | ⟨p, hp, he⟩ | ⟨p, hp, q, hq, hn, he⟩
    · rw [he] at hy
      exact False.elim hy
    · rw [he, Set.mem_singleton_iff] at hy
      exact hy.symm ▸ (Finset.mem_inter.mp hp).1
    · rw [he] at hy
      obtain ⟨pt, pu⟩ := Finset.mem_inter.mp hp
      obtain ⟨qt, qu⟩ := Finset.mem_inter.mp hq
      rcases vertex_on_side (turn u hu) pu qu hn hx' hy with rfl | rfl <;> assumption
  refine ⟨hv, hs, hd, ?_, ?_, fun t ht p hp hf => mem_vertices.mp (site t ht p hp hf), ?_, ?_⟩
  · intro p
    rw [← hc]
    simp
  · intro t ht u hu hne
    rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
    rcases (hm t ht u hu hne).cases with he | ⟨p, _, he⟩ | ⟨p, _, q, _, _, he⟩
    · rw [he, interior_empty]
    · rw [he, ← segment_same ℝ p, empty_segment_interior]
    · rw [he, empty_segment_interior]
  · intro t ht u hu hne
    rcases (hm t ht u hu hne).cases with he | ⟨p, hp, he⟩ | ⟨p, hp, q, hq, hn, he⟩
    · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mpr he)
    · obtain ⟨pt, pu⟩ := Finset.mem_inter.mp hp
      exact Or.inr (Or.inl ⟨p, he, mem_vertices.mp pt, mem_vertices.mp pu⟩)
    · obtain ⟨pt, pu⟩ := Finset.mem_inter.mp hp
      obtain ⟨qt, qu⟩ := Finset.mem_inter.mp hq
      exact Or.inr (Or.inr ⟨p, q, (edge_iff (distinct t ht)).mpr ⟨pt, qt, hn⟩,
        (edge_iff (distinct u hu)).mpr ⟨pu, qu, hn⟩, he⟩)
  · intro t ht a b he x hx hseg
    obtain ⟨ha, hb, hn⟩ := (edge_iff (distinct t ht)).mp he
    exact vertex_on_side (turn t ht) ha hb hn (site t ht x hx (edge_subset ha hb hseg)) hseg

/-- All unordered sides, including boundary sides. A common side occurs once in this union. -/
def edges (T : Finset Tri) : Finset (Sym2 Pt) :=
  T.biUnion fun t => (vertices t).sym2.filter fun e => ¬ e.IsDiag

/-- A pair is in the union precisely when its distinct endpoints occur in one triple,
by `Finset.mem_biUnion`, `Finset.mk_mem_sym2_iff` and `Sym2.mk_isDiag_iff`. -/
theorem mem_edges {p q : Pt} :
    s(p, q) ∈ edges T ↔ ∃ t ∈ T, p ∈ vertices t ∧ q ∈ vertices t ∧ p ≠ q := by
  simp only [edges, Finset.mem_biUnion, Finset.mem_filter, Finset.mk_mem_sym2_iff,
    Sym2.mk_isDiag_iff, ne_eq, and_assoc]

/-- On a triangulation the finset contains exactly the sides given by `isTriangleEdge`. -/
theorem mem_edges_iff_isTriangleEdge (h : isTriangulation S T) {p q : Pt} :
    s(p, q) ∈ edges T ↔ ∃ t ∈ T, isTriangleEdge t.1 t.2.1 t.2.2 p q := by
  rw [mem_edges]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  obtain ⟨a, b, c, _⟩ := h.2.2.1 t ht
  exact (edge_iff ⟨a, b, c⟩).symm

/-- Sum of Euclidean lengths over the side set. The coordinate pairs are placed
in `SteinerRatio.Plane` before measuring distances. -/
def weight (T : Finset Tri) : ℝ :=
  ∑ e ∈ edges T, edgeLength (e.map fun p => !₂[p.1, p.2])

/-- A side contributes the norm of its endpoint difference once, regardless of
how many triangles use it, by `Finset.add_sum_erase` and `SteinerRatio.edgeLength_mk`. -/
theorem weight_eq_add_erase {p q : Pt} (h : s(p, q) ∈ edges T) :
    weight T = ‖(!₂[p.1, p.2] : Plane) - !₂[q.1, q.2]‖ +
      ∑ e ∈ (edges T).erase s(p, q), edgeLength (e.map fun x => !₂[x.1, x.2]) := by
  rw [weight, ← Finset.add_sum_erase _ _ h, ← dist_eq_norm]
  rfl

/-- A triangulation of a noncollinear site set attaining the least sum of side lengths.

Source: Joseph O’Rourke,
[*Problem 1: Minimum Weight Triangulation*](https://topp.openproblem.net/p1),
The Open Problems Project (entry revised 2006), “Statement” for the objective and “Partial and
Related Results” for the distinction from Steiner triangulations. (not read; unverified)

Source: Wolfgang Mulzer and Günter Rote,
[*Minimum-Weight Triangulation is NP-hard*](https://doi.org/10.1145/1346330.1346336) (2008),
[revised technical report](https://arxiv.org/pdf/cs/0601002),
§1.1 and Figure 1, p. 2. (not read; unverified) -/
def IsMinimumWeightTriangulation (S : Finset Pt) (T : Finset Tri) : Prop :=
  ¬ Collinear ℝ (S : Set Pt) ∧ isTriangulation S T ∧ IsMinOn weight {U | isTriangulation S U} T

/-- For a finite noncollinear set of sites, a minimum-weight triangulation is a
straight-line triangulation whose weight is no greater than that of any other
triangulation of the same sites. This is `isMinOn_iff` for the sum over unordered sides. -/
theorem isMinimumWeightTriangulation_iff (hS : ¬ Collinear ℝ (S : Set Pt)) :
    IsMinimumWeightTriangulation S T ↔
      isTriangulation S T ∧ ∀ U, isTriangulation S U → weight T ≤ weight U := by
  rw [IsMinimumWeightTriangulation, and_iff_right hS, isMinOn_iff]
  rfl

end Cslib.Algorithms.Lean.Geometry.MinimumWeightTriangulation
