/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.MinimumOutgoingEdge
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for minimum outgoing edges and minimum spanning trees -/

open SimpleGraph
open scoped BigOperators

namespace Cslib.Algorithms.Lean.MinimumSpanningTree

private abbrev K4 := completeGraph (Fin 4)

private def weight4 (e : K4.edgeSet) : ℝ :=
  if e.val = s(0, 3) then 1 else if e.val = s(1, 2) then -5 else -2

private lemma cut4_edges : (K4.between {0} ({0}ᶜ : Set (Fin 4))).edgeSet =
    {s(0, 1), s(0, 2), s(0, 3)} := by
  ext e
  induction e using Sym2.ind with
  | mk a b =>
    simp only [mem_edgeSet, between_adj, top_adj, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.mem_insert_iff]
    fin_cases a <;> fin_cases b <;> decide

-- The outgoing edges have weights -2, -2, and 1; the even lighter edge 12 stays outside the cut.
example : weight4 ⟨s(0, 1), by decide⟩ = -2 ∧ weight4 ⟨s(0, 2), by decide⟩ = -2 ∧
    weight4 ⟨s(0, 3), by decide⟩ = 1 ∧ weight4 ⟨s(1, 2), by decide⟩ = -5 := by
  norm_num [weight4, Sym2.eq_iff]

private lemma cut4_lower_bound (a b : Fin 4) (hab : K4.Adj a b)
    (ha : a ∈ ({0} : Set (Fin 4))) (hb : b ∉ ({0} : Set (Fin 4))) :
    -2 ≤ weight4 ⟨s(a, b), hab⟩ := by
  have h : s(a, b) ∈ (K4.between {0} ({0}ᶜ : Set (Fin 4))).edgeSet :=
    (mem_edgeSet (G := K4.between {0} ({0}ᶜ : Set (Fin 4)))).mpr
      ((between_adj (G := K4)).mpr ⟨hab, Or.inl ⟨ha, hb⟩⟩)
  rw [cut4_edges] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h <;> norm_num [weight4, h, Sym2.eq_iff]

-- Both equal-weight minimizers qualify, including with the endpoints supplied in reverse order.
example : IsMinimumOutgoingEdge weight4 {0} ⟨s(0, 1), by decide⟩ ∧
    IsMinimumOutgoingEdge weight4 {0} ⟨s(2, 0), by decide⟩ := by
  refine ⟨(isMinimumOutgoingEdge_mk_iff (by decide : K4.Adj 0 1)).mpr ?_,
    (isMinimumOutgoingEdge_mk_iff (by decide : K4.Adj 2 0)).mpr ?_⟩ <;>
    refine ⟨connected_top, by decide, fun a b hab ha hb ↦ ?_⟩ <;>
    simpa only [show ∀ h : K4.Adj 0 1, weight4 ⟨s(0, 1), h⟩ = -2 by
        intro h; norm_num [weight4, Sym2.eq_iff],
      show ∀ h : K4.Adj 2 0, weight4 ⟨s(2, 0), h⟩ = -2 by
        intro h; norm_num [weight4, Sym2.eq_iff]] using cut4_lower_bound a b hab ha hb

example : ¬IsMinimumOutgoingEdge weight4 {0} ⟨s(0, 3), by decide⟩ := by
  intro h
  have hle := ((isMinimumOutgoingEdge_mk_iff _).mp h).2.2 0 1 (by decide) (by decide) (by decide)
  norm_num [weight4, Sym2.eq_iff] at hle

example : ¬IsMinimumOutgoingEdge weight4 {0} ⟨s(1, 2), by decide⟩ := by
  intro h
  have hc := ((isMinimumOutgoingEdge_mk_iff _).mp h).2.1
  simp [show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide] at hc

example : ¬IsMinimumOutgoingEdge weight4 ∅ ⟨s(0, 1), by decide⟩ ∧
    ¬IsMinimumOutgoingEdge weight4 Set.univ ⟨s(0, 1), by decide⟩ := by
  constructor <;> intro h <;> have hc := ((isMinimumOutgoingEdge_mk_iff _).mp h).2.1 <;> simp at hc

-- The only edge leaves {0}, but vertex 2 is isolated, so the graph is outside the definition.
example : ¬IsMinimumOutgoingEdge (G := edge (0 : Fin 3) 1) (fun _ ↦ 0) {0}
    ⟨s(0, 1), by rw [mem_edgeSet, edge_adj]; decide⟩ := by
  intro h
  have hconn := ((isMinimumOutgoingEdge_mk_iff _).mp h).1
  have hisolated : (edge (0 : Fin 3) 1).neighborSet 2 = ∅ := by
    ext v
    simp [edge_adj, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  exact not_reachable_of_neighborSet_right_eq_empty (by decide : (0 : Fin 3) ≠ 2) hisolated
    (hconn 0 2)

-- The path 0–1–2 has no edge inside {0, 2}, so no subtree of any MST has that vertex set.
-- Nevertheless 01 is a minimum outgoing edge of the set when all weights are zero.
example : ¬((starGraph (1 : Fin 3)).induce {0, 2}).Connected ∧
    IsMinimumOutgoingEdge (G := starGraph (1 : Fin 3)) (fun _ ↦ 0) {0, 2}
      ⟨s(0, 1), starGraph_center_adj' (by decide)⟩ := by
  refine ⟨?_, ?_⟩
  · have hind : (starGraph (1 : Fin 3)).induce {0, 2} = ⊥ := by
      have hne (v : ({0, 2} : Set (Fin 3))) : v.val ≠ 1 := by
        intro h
        have hv := v.property
        rw [h] at hv
        exact (by decide : (1 : Fin 3) ∉ ({0, 2} : Set (Fin 3))) hv
      ext a b
      simp [hne a, hne b]
    intro hc
    have hr := hc ⟨0, by decide⟩ ⟨2, by decide⟩
    rw [hind, reachable_bot] at hr
    exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Subtype.val hr)
  · apply (isMinimumOutgoingEdge_mk_iff _).mpr
    exact ⟨connected_starGraph 1, Or.inl ⟨by decide, by decide⟩, fun _ _ _ _ _ ↦ le_rfl⟩

-- A client can retrieve the weight bound for any adjacent pair leaving the fragment.
example (h : IsMinimumOutgoingEdge weight4 {0} ⟨s(0, 1), by decide⟩) :
    weight4 ⟨s(0, 1), by decide⟩ ≤ weight4 ⟨s(0, 3), by decide⟩ :=
  ((isMinimumOutgoingEdge_mk_iff _).mp h).2.2 0 3 (by decide) (by decide) (by decide)

private abbrev K3 := completeGraph (Fin 3)

private def weight3 (e : K3.edgeSet) : ℝ := if (0 : Fin 3) ∈ e.val then -2 else 1

private noncomputable abbrev extendedWeight3 : Sym2 (Fin 3) → ℝ :=
  Function.extend Subtype.val weight3 (fun _ ↦ 0)

private lemma extendedWeight3_of_mem {e : Sym2 (Fin 3)} (he : e ∈ K3.edgeSet) :
    extendedWeight3 e = weight3 ⟨e, he⟩ :=
  Subtype.val_injective.extend_apply weight3 _ ⟨e, he⟩

private lemma star_zero_edges : (Set.toFinite (starGraph (0 : Fin 3)).edgeSet).toFinset =
    {s(0, 1), s(0, 2)} := by
  ext e
  induction e using Sym2.ind with
  | mk a b =>
    simp only [Set.Finite.mem_toFinset, mem_edgeSet, starGraph_adj, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases a <;> fin_cases b <;> decide

private lemma star_one_edges : (Set.toFinite (starGraph (1 : Fin 3)).edgeSet).toFinset =
    {s(0, 1), s(1, 2)} := by
  ext e
  induction e using Sym2.ind with
  | mk a b =>
    simp only [Set.Finite.mem_toFinset, mem_edgeSet, starGraph_adj, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases a <;> fin_cases b <;> decide

-- The stars at 0 and at 1 independently sum to -4 and -1, respectively.
private lemma star_zero_cost :
    (∑ e ∈ (Set.toFinite (starGraph (0 : Fin 3)).edgeSet).toFinset, extendedWeight3 e) = -4 := by
  rw [star_zero_edges, Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [extendedWeight3_of_mem (by decide : s(0, 1) ∈ K3.edgeSet),
    extendedWeight3_of_mem (by decide : s(0, 2) ∈ K3.edgeSet), weight3, Sym2.mem_iff]

private lemma star_one_cost :
    (∑ e ∈ (Set.toFinite (starGraph (1 : Fin 3)).edgeSet).toFinset, extendedWeight3 e) = -1 := by
  rw [star_one_edges, Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [extendedWeight3_of_mem (by decide : s(0, 1) ∈ K3.edgeSet),
    extendedWeight3_of_mem (by decide : s(1, 2) ∈ K3.edgeSet), weight3, Sym2.mem_iff]

-- Every spanning tree has two edges and each edge weighs at least -2, so none beats -4.
private lemma spanningTree_lower_bound (H : SimpleGraph (Fin 3)) (hH : H.IsTree) :
    -4 ≤ ∑ e ∈ (Set.toFinite H.edgeSet).toFinset, extendedWeight3 e := by
  have hcard := hH.ncard_edgeSet_add_one
  rw [Set.ncard_eq_toFinset_card H.edgeSet (Set.toFinite H.edgeSet), Nat.card_fin] at hcard
  have htwo : (Set.toFinite H.edgeSet).toFinset.card = 2 := by omega
  calc
    (-4 : ℝ) = ∑ _e ∈ (Set.toFinite H.edgeSet).toFinset, (-2 : ℝ) := by
      norm_num [Finset.sum_const, htwo]
    _ ≤ _ := Finset.sum_le_sum fun e he ↦ by
      have heH : e ∈ H.edgeSet := by simpa only [Set.Finite.mem_toFinset] using he
      have heK : e ∈ K3.edgeSet := edgeSet_mono (le_top : H ≤ K3) heH
      rw [extendedWeight3_of_mem heK, weight3]
      split <;> norm_num

example : IsMinimumSpanningTree weight3 (starGraph (0 : Fin 3)) := by
  apply isMinimumSpanningTree_iff.mpr
  refine ⟨le_top, isTree_starGraph 0, fun H _ hH ↦ ?_⟩
  change (∑ e ∈ (Set.toFinite (starGraph (0 : Fin 3)).edgeSet).toFinset, extendedWeight3 e) ≤
    ∑ e ∈ (Set.toFinite H.edgeSet).toFinset, extendedWeight3 e
  rw [star_zero_cost]
  exact spanningTree_lower_bound H hH

example : ¬IsMinimumSpanningTree weight3 (starGraph (1 : Fin 3)) := by
  intro h
  have hle := (isMinimumSpanningTree_iff.mp h).2.2 _ le_top (isTree_starGraph (0 : Fin 3))
  change (∑ e ∈ (Set.toFinite (starGraph (1 : Fin 3)).edgeSet).toFinset, extendedWeight3 e) ≤
    ∑ e ∈ (Set.toFinite (starGraph (0 : Fin 3)).edgeSet).toFinset, extendedWeight3 e at hle
  rw [star_one_cost, star_zero_cost] at hle
  norm_num at hle

example : ¬IsMinimumSpanningTree weight3 (⊥ : SimpleGraph (Fin 3)) := by
  intro h
  have hcard := (isMinimumSpanningTree_iff.mp h).2.1.ncard_edgeSet_add_one
  simp at hcard

-- The star centered at 0 is a tree, but edge 02 is absent from the ambient path 0–1–2.
-- With all weights zero, containment is what disqualifies it.
example : (starGraph (0 : Fin 3)).IsTree ∧
    ¬IsMinimumSpanningTree (G := starGraph (1 : Fin 3)) (fun _ ↦ 0) (starGraph 0) := by
  refine ⟨isTree_starGraph 0, ?_⟩
  have hmissing : ¬(starGraph (1 : Fin 3)).Adj 0 2 := by
    rw [starGraph_adj]
    decide
  intro h
  have hcontained := (isMinimumSpanningTree_iff.mp h).1
  exact hmissing (hcontained (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 2)))

end Cslib.Algorithms.Lean.MinimumSpanningTree
