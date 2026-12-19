/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialComplex.ManifoldGraphConnectivity

/-!
# Tests for simplicial pseudomanifolds and their graph connectivity

The triangle boundary is a normal rank-two example with banner number zero.
A single edge is pure and banner of rank two, and fails the connectivity conclusion.
Two isolated points exercise the dimension-zero bound.
-/

-- These fixtures and checks are private to the test module.
set_option linter.privateModule false

open Finset PreAbstractSimplicialComplex

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
/-- The nonempty subsets of `Fin n` of size at most `r`. -/
private def boundedComplex (n r : ℕ) (hr : 1 ≤ r) : AbstractSimplicialComplex (Fin n) where
  faces := {s | s.Nonempty ∧ s.card ≤ r}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hsub ht =>
    ⟨ht, (card_le_card hsub).trans hs.2⟩⟩
  singleton_mem v := ⟨singleton_nonempty v, by simpa using hr⟩

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
private abbrev triangle : PreAbstractSimplicialComplex (Fin 3) :=
  (boundedComplex 3 2 (by decide)).toPreAbstractSimplicialComplex

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
private theorem triangle_face (s : Finset (Fin 3)) :
    (s = ∅ ∨ s ∈ triangle) ↔ s.card ≤ 2 := by
  constructor
  · rintro (rfl | ⟨_, hc⟩)
    · decide
    · exact hc
  · intro hc
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact Or.inl rfl
    · exact Or.inr ⟨hs, hc⟩

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
private theorem triangle_pure : triangle.IsPure 2 := by
  apply isPure_iff.mpr
  intro s hs
  obtain ⟨t, hst, -, htc⟩ := exists_subsuperset_card_eq (subset_univ s)
    ((triangle_face s).mp hs) (by decide : 2 ≤ (univ : Finset (Fin 3)).card)
  exact ⟨t, (triangle_face t).mpr htc.le, hst, htc⟩

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
private theorem triangle_boundary : triangle.IsTriangleBoundary := by
  exact isTriangleBoundary_iff.mpr ⟨univ, by decide, fun t => by
    change (t.Nonempty ∧ t.card ≤ 2) ↔ t.Nonempty ∧ t ⊆ univ ∧ t.card ≤ 2
    simp⟩

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
private theorem triangle_bannerNumber : triangle.bannerNumber 2 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply bannerNumber_le
  intro s hs hcard
  rw [card_eq_zero.mp hcard, link_empty]
  exact Or.inr triangle_boundary

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
private theorem triangle_normal : triangle.IsNormalPseudomanifold 2 := by
  apply isNormalPseudomanifold_iff.mpr
  refine ⟨triangle_pure, ?_, ?_, ?_⟩
  · intro s _ hs
    have hc : (univ \ s).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin]
      omega
    obtain ⟨a, b, hab, he⟩ := card_eq_two.mp hc
    have outside_iff (v : Fin 3) : v ∉ s ↔ v = a ∨ v = b := by
      simpa [mem_sdiff] using (show v ∈ (univ \ s) ↔ v ∈ ({a, b} : Finset (Fin 3)) by rw [he])
    refine ⟨a, b, hab, (outside_iff a).mpr (Or.inl rfl), (outside_iff b).mpr (Or.inr rfl), ?_⟩
    intro v hv
    exact ⟨fun _ => (outside_iff v).mp hv, fun _ => ⟨insert_nonempty _ _, by
      rw [card_insert_of_notMem hv]
      omega⟩⟩
  · apply isStronglyConnected_iff.mpr
    refine ⟨⟨{0, 1}, (isFacet_iff_of_isPure triangle_pure).mpr
      ⟨Or.inr ⟨by decide, by decide⟩, by decide⟩⟩, ?_⟩
    intro s t hs ht
    by_cases he : s = t
    · subst t
      exact .refl
    apply Relation.ReflTransGen.single
    have hsc := ((isFacet_iff_of_isPure triangle_pure).mp hs).2
    have htc := ((isFacet_iff_of_isPure triangle_pure).mp ht).2
    have hu := card_le_card (subset_univ (s ∪ t))
    rw [card_univ, Fintype.card_fin] at hu
    have hi : (s ∩ t).card < 2 := by
      by_contra! h
      have hst := eq_of_subset_of_card_le inter_subset_left (hsc ▸ h)
      have hst' : s ⊆ t := hst ▸ inter_subset_right
      exact he (eq_of_subset_of_card_le hst' (htc.trans hsc.symm).le)
    apply isFacetAdjacent_iff.mpr
    refine ⟨hs, ht, he, ?_⟩
    have hsum := card_union_add_card_inter s t
    omega
  · intro s hs hc
    rw [card_eq_zero.mp (by omega : s.card = 0), link_empty]
    have : Nonempty {v : Fin 3 // ({v} : Finset (Fin 3)) ∈ triangle} :=
      ⟨⟨0, ⟨by decide, by decide⟩⟩⟩
    constructor
    intro x y
    by_cases he : x = y
    · subst y
      exact .rfl
    apply SimpleGraph.Adj.reachable
    apply oneSkeleton_adj.mpr
    refine ⟨fun h => he (Subtype.ext h), insert_nonempty _ _, ?_⟩
    change ({x.val, y.val} : Finset (Fin 3)).card ≤ 2
    rcases card_pair_eq_one_or_two (a := x.val) (b := y.val) with h | h <;> simp [h]

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
private theorem vertex_in_triangle_link : ({1} : Finset (Fin 3)) ∈ triangle.link {0} := by
  apply mem_link_iff.mpr
  exact ⟨by decide, by decide, ⟨by decide, by decide⟩⟩

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
private theorem link_excludes_linking_vertex : ({0} : Finset (Fin 3)) ∉ triangle.link {0} := by
  intro h
  have := (mem_link_iff.mp h).2.1
  exact (by decide : ¬ Disjoint ({0} : Finset (Fin 3)) {0}) this

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
private theorem iterated_link : (triangle.link {0}).link {1} = triangle.link ({0, 1} : Finset (Fin 3)) := by
  simpa only [pair_comm, singleton_union] using
    (link_link (K := triangle) (s := {0}) (t := {1}) (by decide))

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
private theorem facet_link_has_rank_zero : (triangle.link ({0, 1} : Finset (Fin 3))).IsNormalPseudomanifold 0 := by
  simpa only [show (2 - ({0, 1} : Finset (Fin 3)).card : ℕ) = 0 from by decide] using
    triangle_normal.link (s := {0, 1}) (Or.inr ⟨by decide, by decide⟩)

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
private theorem empty_facet_at_rank_zero : (⊥ : PreAbstractSimplicialComplex (Fin 3)).IsFacet ∅ := by
  refine isFacet_iff.mpr ⟨Or.inl rfl, ?_⟩
  rintro t (rfl | ht) _
  · rfl
  · exact False.elim ht

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
private theorem triangle_adjacency : triangle.oneSkeleton.Adj (0 : Fin 3) 1 :=
  oneSkeleton_adj.mpr ⟨by decide, ⟨by decide, by decide⟩⟩

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
private theorem triangle_fails_banner_condition : ¬ triangle.IsBanner 2 := by
  intro h
  apply (isBanner_iff.mp h).2
  refine ⟨univ, by decide, fun x hx => Or.inr ⟨?_, ?_⟩⟩
  · rw [← card_pos, card_erase_of_mem hx, card_univ, Fintype.card_fin]
    decide
  · rw [card_erase_of_mem hx, card_univ, Fintype.card_fin]

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
private theorem banner_number_characterizes_triangle : triangle.IsBanner 2 ∨ triangle.IsTriangleBoundary := by
  have h := bannerNumber_property triangle_pure ∅ (Or.inl rfl)
  simpa only [triangle_bannerNumber, card_empty, link_empty, Nat.sub_zero, forall_const] using h

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
private theorem triangle_is_two_connected : triangle.oneSkeleton.IsVertexConnected 2 := by
  have h := (boundedComplex 3 2 (by decide)).oneSkeleton_isVertexConnected 1 triangle_normal
  simpa only [show 2 * 1 = 2 by decide, show
    (boundedComplex 3 2 (by decide)).toPreAbstractSimplicialComplex.bannerNumber 2 = 0
    from triangle_bannerNumber, Nat.sub_zero] using h

-- Dropping normality would give 2-connectivity for this pure banner complex on two vertices.
set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture or test.
private theorem single_edge_refutes_unconditional_bound :
    let K := (boundedComplex 2 2 (by decide)).toPreAbstractSimplicialComplex
    K.IsPure 2 ∧ K.IsBanner 2 ∧ ¬ K.IsNormalPseudomanifold 2 ∧
      ¬ K.oneSkeleton.IsVertexConnected (2 * 1 - K.bannerNumber 2) := by
  let K := (boundedComplex 2 2 (by decide)).toPreAbstractSimplicialComplex
  have hfull : (univ : Finset (Fin 2)) ∈ K := ⟨by decide, by decide⟩
  have hp : K.IsPure 2 := isPure_iff.mpr fun {_} _ =>
    ⟨univ, Or.inr hfull, subset_univ _, by decide⟩
  have hb : K.IsBanner 2 := by
    refine isBanner_iff.mpr ⟨?_, ?_⟩
    · intro s hc _ _ _
      exact Or.inr ⟨card_pos.mp (by omega), hc.le⟩
    · rintro ⟨s, hc, _⟩
      have hle := card_le_univ s
      rw [Fintype.card_fin] at hle
      omega
  have hb0 : K.bannerNumber 2 = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply bannerNumber_le
    intro s _ hc
    rw [card_eq_zero.mp hc, link_empty, Nat.sub_zero]
    exact Or.inl hb
  refine ⟨hp, hb, ?_, ?_⟩
  · intro hn
    obtain ⟨a, b, hab, ha, hb, _⟩ := (isNormalPseudomanifold_iff.mp hn).2.1
      (s := {0}) (Or.inr ⟨by decide, by decide⟩) (by decide)
    have hsub : ({a, b} : Finset (Fin 2)) ⊆ (univ.erase 0) := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_erase, mem_univ, and_true]
      simpa using And.intro ha hb
    have hc := card_le_card hsub
    rw [card_pair hab] at hc
    exact (by decide : ¬ 2 ≤ (univ.erase (0 : Fin 2)).card) hc
  · rw [hb0]
    intro h
    exact (by decide : ¬ 2 < Fintype.card (Fin 2)) h.card_gt
set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture.
private theorem triangle_pair_mem : ({0, 1} : Finset (Fin 3)) ∈ triangle :=
  ⟨by decide, by decide⟩

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture.
private theorem triangle_pair_facet : triangle.IsFacet ({0, 1} : Finset (Fin 3)) :=
  (isFacet_iff_of_isPure triangle_pure).mpr ⟨Or.inr triangle_pair_mem, by decide⟩

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : ({0, 1} : Finset (Fin 3)).card ≤ 2 :=
  triangle_pure.face_card_le (Or.inr triangle_pair_mem)

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : ∃ F, triangle.IsFacet F :=
  triangle_pure.exists_facet

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : ∃ F, triangle.IsFacet F ∧ ({0} : Finset (Fin 3)) ⊆ F :=
  triangle_pure.exists_facet_superset (Or.inr ⟨by decide, by decide⟩)

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : triangle.link ({0} : Finset (Fin 3)) ≤ triangle :=
  link_le _ _

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : (triangle.link ({0} : Finset (Fin 3))).IsPure 1 := by
  simpa only [card_singleton, Nat.reduceSub] using
    triangle_pure.link (s := {0}) (Or.inr ⟨by decide, by decide⟩)

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : {v : Fin 3 | {v} ∈ triangle.link {0}} ⊆ {v : Fin 3 | {v} ∈ triangle} :=
  link_vertices_subset _ _

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : ({1} : Finset (Fin 3)) ∈ triangle.link {0} :=
  mem_vertex_link_iff.mpr triangle_adjacency

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : ({0} : Finset (Fin 3)) ∉ triangle.link {0} :=
  vertex_not_mem_link _ _

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : (triangle.link ({0} : Finset (Fin 3))).IsFacet {1} :=
  (isFacet_link_iff (K := triangle) (Or.inr ⟨by decide, by decide⟩)).mpr
    ⟨by decide, by simpa only [singleton_union, pair_comm] using triangle_pair_facet⟩

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : {v : Fin 3 | {v} ∈ triangle}.Nonempty :=
  triangle_pure.vertices_nonempty (by decide)

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : (triangle.oneSkeleton.induce {v | {v} ∈ triangle}).Connected :=
  triangle_normal.connected_oneSkeleton (by decide)

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture.
private theorem triangle_link_adjacent :
    (triangle.link ({0} : Finset (Fin 3))).IsFacetAdjacent 1 {1} {2} := by
  have h0 : ({0} : Finset (Fin 3)) ∈ triangle := ⟨by decide, by decide⟩
  have h02 : triangle.IsFacet ({2, 0} : Finset (Fin 3)) :=
    (isFacet_iff_of_isPure triangle_pure).mpr ⟨Or.inr ⟨by decide, by decide⟩, by decide⟩
  refine ⟨(isFacet_link_iff (Or.inr h0)).mpr
    ⟨by decide, by simpa only [singleton_union, pair_comm] using triangle_pair_facet⟩,
    (isFacet_link_iff (Or.inr h0)).mpr ⟨by decide, by simpa only [singleton_union] using h02⟩,
    by decide, by decide⟩

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : triangle.IsFacetAdjacent 2 ({1} ∪ {0}) ({2} ∪ {0}) :=
  IsFacetAdjacent.lift_link (r := 2) triangle_link_adjacent

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : Relation.ReflTransGen (triangle.IsFacetAdjacent 2) ({1} ∪ {0}) ({2} ∪ {0}) :=
  IsFacetAdjacent.lift_link_path (r := 2) (.single triangle_link_adjacent)

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : triangle.IsStronglyConnected 2 :=
  IsStronglyConnected.of_isPure_of_connected_links triangle_pure triangle_normal.2.2.2

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : (((triangle.link ∅).link ∅).oneSkeleton.induce
    {v | {v} ∈ (triangle.link ∅).link ∅}).Connected :=
  connected_links_link triangle_normal.2.2.2 (Or.inl rfl) (Or.inl rfl) (by decide)

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : 3 ≤ Set.encard {v : Fin 3 | {v} ∈ triangle} :=
  triangle_normal.le_encard_vertices (by decide)

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : triangle.oneSkeleton.IsCycles :=
  triangle_normal.isCycles_oneSkeleton

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : ((⊥ : PreAbstractSimplicialComplex ℕ).link ∅).IsNormalPseudomanifold 0 := by
  have hn : (⊥ : PreAbstractSimplicialComplex ℕ).IsNormalPseudomanifold 0 := by
    have hp : (⊥ : PreAbstractSimplicialComplex ℕ).IsPure 0 := by
      rintro s (rfl | hs)
      · exact ⟨∅, Or.inl rfl, Subset.rfl, rfl⟩
      · exact False.elim hs
    have hl : ∀ ⦃s : Finset ℕ⦄,
        (s = ∅ ∨ s ∈ (⊥ : PreAbstractSimplicialComplex ℕ)) → s.card + 2 ≤ 0 →
        (((⊥ : PreAbstractSimplicialComplex ℕ).link s).oneSkeleton.induce
          {v | {v} ∈ (⊥ : PreAbstractSimplicialComplex ℕ).link s}).Connected := by
      intro s _ h
      omega
    refine ⟨hp, ?_, .of_isPure_of_connected_links hp hl, hl⟩
    intro s _ h
    omega
  simpa only [card_empty, Nat.sub_zero] using hn.link (s := ∅) (Or.inl rfl)

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture.
private abbrev twoPoints : PreAbstractSimplicialComplex (Fin 2) :=
  (boundedComplex 2 1 (by decide)).toPreAbstractSimplicialComplex

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture.
private theorem twoPoints_pure : twoPoints.IsPure 1 := by
  rintro s (rfl | hs)
  · exact ⟨{0}, Or.inr ⟨by decide, by decide⟩, empty_subset _, by decide⟩
  · exact ⟨s, Or.inr hs, Subset.rfl, le_antisymm hs.2 (card_pos.mpr hs.1)⟩

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture.
private theorem twoPoints_normal : twoPoints.IsNormalPseudomanifold 1 := by
  have hl : ∀ ⦃s : Finset (Fin 2)⦄, (s = ∅ ∨ s ∈ twoPoints) → s.card + 2 ≤ 1 →
      ((twoPoints.link s).oneSkeleton.induce {v | {v} ∈ twoPoints.link s}).Connected := by
    intro s _ h
    omega
  refine ⟨twoPoints_pure, ?_, .of_isPure_of_connected_links twoPoints_pure hl, hl⟩
  intro s _ hs
  obtain rfl : s = ∅ := card_eq_zero.mp (by omega)
  refine ⟨0, 1, by decide, by simp, by simp, fun v _ => ?_⟩
  change ((insert v ∅ : Finset (Fin 2)).Nonempty ∧
    (insert v (∅ : Finset (Fin 2))).card ≤ 1) ↔ v = 0 ∨ v = 1
  simp only [insert_empty, singleton_nonempty, card_singleton, le_refl, and_self, true_iff]
  omega

set_option maxHeartbeats 200000 in
-- Bound elaboration of this fixture.
private theorem twoPoints_bannerNumber : twoPoints.bannerNumber 1 = 2 := by
  have hle : twoPoints.bannerNumber 1 ≤ 2 := by
    apply bannerNumber_le
    intro s hs hc
    have := twoPoints_pure.face_card_le hs
    omega
  have notTriangle (K : PreAbstractSimplicialComplex (Fin 2)) : ¬ K.IsTriangleBoundary := by
    rintro ⟨s, hs, -⟩
    have h := card_le_univ s
    simp only [Fintype.card_fin, hs] at h
    omega
  have h0 : twoPoints.bannerNumber 1 ≠ 0 := by
    intro hb
    rcases bannerNumber_property twoPoints_pure ∅ (Or.inl rfl) (by simp [hb]) with h | h
    · rw [link_empty, hb, Nat.sub_zero] at h
      exact h.2 ⟨univ, by decide, fun x hx => Or.inr
        ⟨by rw [← card_pos, card_erase_of_mem hx, card_univ, Fintype.card_fin]; decide,
          by rw [card_erase_of_mem hx, card_univ, Fintype.card_fin]⟩⟩
    · exact notTriangle _ h
  have h1 : twoPoints.bannerNumber 1 ≠ 1 := by
    intro hb
    rcases bannerNumber_property twoPoints_pure {0} (Or.inr ⟨by decide, by decide⟩)
      (by simp [hb]) with h | h
    · rw [hb, Nat.sub_self] at h
      exact h.2 ⟨{0}, by decide, fun x hx => Or.inl (by simp_all)⟩
    · exact notTriangle _ h
  omega

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : twoPoints.oneSkeleton.IsVertexConnected 0 ∧
    ¬ twoPoints.oneSkeleton.IsVertexConnected 1 := by
  have h := (boundedComplex 2 1 (by decide)).oneSkeleton_isVertexConnected 0 twoPoints_normal
  change twoPoints.oneSkeleton.IsVertexConnected (2 * 0 - twoPoints.bannerNumber 1) at h
  refine ⟨by simpa only [twoPoints_bannerNumber, Nat.mul_zero, Nat.zero_sub] using h, ?_⟩
  intro h
  have hc := h.connected (by decide)
  obtain ⟨p⟩ := hc.preconnected (0 : Fin 2) 1
  cases p with
  | @cons _ v _ hadj _ =>
    obtain ⟨hne, hface⟩ := oneSkeleton_adj.mp hadj
    have hle : ({0, v} : Finset (Fin 2)).card ≤ 1 := hface.2
    rw [card_pair hne] at hle
    exact (by decide : ¬ 2 ≤ 1) hle

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example :
    let K := (boundedComplex 3 3 (by decide)).toPreAbstractSimplicialComplex
    (K.oneSkeleton.induce (↑({0, 1} : Finset (Fin 3)) : Set (Fin 3))).Preconnected := by
  let K := (boundedComplex 3 3 (by decide)).toPreAbstractSimplicialComplex
  have hF : (univ : Finset (Fin 3)) ∈ K := ⟨by decide, by decide⟩
  exact K.preconnected_oneSkeleton_induce_of_subset (Or.inr hF) (subset_univ _)

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example :
    (triangle.oneSkeleton.induce {v : Fin 3 | {v} ∈ triangle ∧ v ≠ 0}).Reachable
      ⟨1, ⟨by decide, by decide⟩, by decide⟩ ⟨2, ⟨by decide, by decide⟩, by decide⟩ :=
  triangle_normal.cycle_two_step_avoid triangle_adjacency
    (oneSkeleton_adj.mpr ⟨by decide, ⟨by decide, by decide⟩⟩)

set_option maxHeartbeats 200000 in
-- Bound elaboration of this test.
example : letI := Classical.decPred (fun v : Fin 3 => ({v} : Finset (Fin 3)) ∈ triangle)
    (triangle.oneSkeleton.induce {v : Fin 3 | {v} ∈ triangle}).IsVertexConnected 2 := by
  let _ := Classical.decPred (fun v : Fin 3 => ({v} : Finset (Fin 3)) ∈ triangle)
  exact triangle_normal.isVertexConnected_two_induce
