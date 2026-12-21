/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ForestUnionCertificate
import MathlibExtTest.Combinatorics.Graph.WeightedCactus
import Mathlib.Tactic.FinCases

/-!
# Tests for greedy forest certificates

A bundle of three parallel edges with a loop makes the edge bound and the failure threshold
sharp at once. In a different multigraph with a pendant vertex the certificate must keep an entire
two-label cut at threshold two, not just preserve the global minimum cut of size one.
-/

namespace ForestUnionCertificateTest

open Graph Set MathlibExtTest.Combinatorics.GraphWeightedCactus

private abbrev V := Fin 2
private abbrev E := Fin 4
private def ends (e : E) : V × V := if e = 3 then (0, 0) else (0, 1)
private abbrev G := ofEnds ends
private abbrev mainEdges : Set E := ↑({0, 1, 2} : Finset E)
private abbrev shore : Set V := {0}
private abbrev x : G.vertexSet := ⟨0, trivial⟩
private abbrev y : G.vertexSet := ⟨1, trivial⟩

private theorem card_three : mainEdges.ncard = 3 := by
  rw [Set.ncard_coe_finset]; decide

private theorem nonloop {e : E} (h : e ∈ mainEdges) : G.IsLink e 0 1 := by
  exact Or.inl (ite_eq_right (by fin_cases e <;> simp_all [mainEdges] : e ≠ 3))

private theorem boundary : G.edgeCut shore = mainEdges := by
  ext e; by_cases h : e ∈ mainEdges
  · exact iff_of_true ((nonloop h).mem_edgeCut_iff.mpr (.inl ⟨rfl, by decide⟩)) h
  · obtain rfl : e = 3 := by fin_cases e <;> simp_all [mainEdges]
    have loop : G.IsLink 3 0 0 := Or.inl rfl
    simp [loop.mem_edgeCut_iff, mainEdges]

-- One member of a parallel bundle is not a bridge, even though its simple support is a tree.
example : ¬ G.IsBridge 0 ∧ ¬ G.IsBridge 3 := by
  refine ⟨?_, ?_⟩
  · rw [isBridge_iff_not_reachable (nonloop (e := 0) (by decide))]
    exact fun h ↦ h (.single ⟨1, nonloop (by decide), by decide⟩)
  · exact (show G.IsLoopAt 3 0 from Or.inl rfl).not_isBridge

-- Any two greedy layers retain two distinct parallel labels and omit the loop. Removing
-- one arbitrary label still leaves the two vertices connected; removing the two retained
-- labels disconnects the certificate, while an omitted parallel edge survives in G.
example : ∃ A : Set E, A.ncard = 2 ∧ 3 ∉ A ∧
    (∀ e : E, ((G.restrict A).deleteEdges {e}).toSimpleGraph.Reachable x y) ∧
    ¬ ((G.restrict A).deleteEdges A).toSimpleGraph.Reachable x y ∧
    (G.deleteEdges A).toSimpleGraph.Reachable x y := by
  have vertices : G.vertexSet.Nonempty := ⟨0, trivial⟩
  obtain ⟨F, layers, all⟩ := exists_nested_forest_certificates G vertices
  let A := ⋃ j < 2, F j
  have bound : A.ncard ≤ 2 := by
    have := (all 2).1
    rwa [show G.vertexSet.ncard = 2 by exact (Set.ncard_univ V).trans (Nat.card_fin 2)] at this
  have missing : ¬ mainEdges ⊆ A := fun sub ↦ by
    have le := Set.ncard_le_ncard sub; rw [card_three] at le; omega
  obtain ⟨f, hf, out⟩ := Set.not_subset.mp missing
  have no : (G.restrict A).edgeCut shore ≠ G.edgeCut shore := by
    intro eq; have hit : f ∈ (G.restrict A).edgeCut shore := eq.symm ▸ boundary.symm ▸ hf
    exact out ((G.restrict A).edgeCut_subset_edgeSet hit).2
  have cap := ((forest_union_cut_certificate G vertices F layers 2).2.1 shore).resolve_left no
  change 2 ≤ ((G.restrict A).edgeCut shore).ncard at cap
  have le : ((G.restrict A).edgeCut shore).ncard ≤ A.ncard := Set.ncard_le_ncard
    (fun e he ↦ ((G.restrict A).edgeCut_subset_edgeSet he).2)
  have xy : x ≠ y := fun eq ↦ (by decide : (0 : V) ≠ 1) (congrArg Subtype.val eq)
  have loop : 3 ∉ A := by
    rintro h; obtain ⟨j, _, h3⟩ := Set.mem_iUnion₂.mp h
    have bridge := (layers j).prop.2 3 h3
    have link : (G.restrict (F j)).IsLoopAt 3 0 := ⟨h3, Or.inl rfl⟩
    exact link.not_isBridge bridge
  refine ⟨A, by omega, loop, ?_, ?_, ?_⟩
  · intro e; apply ((all 2).2 {e} (by simp) x y).mpr
    have another : ∃ g ∈ mainEdges, g ≠ e := by
      by_cases h : e = 0
      · exact ⟨1, by decide, h ▸ (by decide : (1 : E) ≠ 0)⟩
      · exact ⟨0, by decide, Ne.symm h⟩
    obtain ⟨g, hg, ne⟩ := another
    exact SimpleGraph.Adj.reachable ⟨xy, g, nonloop hg, ne⟩
  · have bot : ((G.restrict A).deleteEdges A).toSimpleGraph = ⊥ := by
      apply SimpleGraph.eq_bot_iff_forall_not_adj.mpr
      rintro u v ⟨_, e, ⟨mem, _⟩, absent⟩; exact absent mem
    rw [bot]; exact fun r ↦ xy (SimpleGraph.reachable_bot.mp r)
  · exact SimpleGraph.Adj.reachable ⟨xy, f, nonloop hf, out⟩

-- Cut cardinality exactly k is still preserved with its edge labels. Here the parallel
-- pair must both be kept at k = 2, as must the singleton pendant edge.
example : ∃ A : Set (Fin 3), (withPendant.restrict A).edgeCut {0} = {0, 1} ∧
    (withPendant.restrict A).edgeCut {2} = {2} := by
  obtain ⟨F, hf, _⟩ := exists_nested_forest_certificates withPendant ⟨0, trivial⟩
  have cuts := (forest_union_cut_certificate withPendant ⟨0, trivial⟩ F hf 2).2.2.1
  have e0 : withPendant.IsLink 0 0 1 := Or.inl rfl
  have e1 : withPendant.IsLink 1 0 1 := Or.inl rfl
  have e2 : withPendant.IsLink 2 1 2 := Or.inl rfl
  have left : withPendant.edgeCut {0} = {0, 1} := by
    ext e; fin_cases e <;> simp [e0.mem_edgeCut_iff, e1.mem_edgeCut_iff, e2.mem_edgeCut_iff]
  have right : withPendant.edgeCut {2} = {2} := by
    ext e; fin_cases e <;> simp [e0.mem_edgeCut_iff, e1.mem_edgeCut_iff, e2.mem_edgeCut_iff]
  exact ⟨_, (cuts {0} (by rw [left, Set.ncard_pair (by decide)])).trans left,
    (cuts {2} (by simp [right])).trans right⟩

-- For the same graph the actual local minimum cut between 0 and 1 in the kth prefix is
-- min(3,k), including k=0 and thresholds above the total number of non-loop edges.
example (k : ℕ) : ∃ A : Set E,
    sInf ((fun S ↦ ((G.restrict A).edgeCut S).ncard) '' {S : Set V | 0 ∈ S ∧ 1 ∉ S}) =
      min 3 k := by
  let D := {S : Set V | 0 ∈ S ∧ 1 ∉ S}
  have single : D = {shore} := by
    ext S; change (0 ∈ S ∧ 1 ∉ S) ↔ S = shore; constructor
    · rintro ⟨hit, miss⟩; ext v; fin_cases v <;> simp [shore, hit, miss]
    · rintro rfl; exact ⟨rfl, by decide⟩
  have vertices : G.vertexSet.Nonempty := ⟨0, trivial⟩
  obtain ⟨F, layers, _⟩ := exists_nested_forest_certificates G vertices
  let A := ⋃ j < k, F j
  have cert := forest_union_cut_certificate G vertices F layers k
  have size : A.ncard ≤ k := by
    simpa only [show G.vertexSet.ncard = 2 from (Set.ncard_univ V).trans (Nat.card_fin 2),
      Nat.reduceSub, Nat.mul_one] using cert.1
  have edges : ((G.restrict A).edgeCut shore).ncard ≤ k := (Set.ncard_le_ncard
    (fun e he ↦ ((G.restrict A).edgeCut_subset_edgeSet he).2 :
      (G.restrict A).edgeCut shore ⊆ A)).trans size
  have trunc := cert.2.2.2 D
  change min (sInf ((fun S ↦ ((G.restrict A).edgeCut S).ncard) '' D)) k = _ at trunc
  refine ⟨A, ?_⟩
  change sInf ((fun S ↦ ((G.restrict A).edgeCut S).ncard) '' D) = _
  simpa [single, boundary, card_three, min_eq_left edges] using trunc

-- With a single vertex all edges may be loops and the edge budget is zero for every threshold.
example (k : ℕ) : ∃ A : Set Bool, A = ∅ ∧ ∀ D : Set Bool, D.encard < k →
    ∀ x y : (Graph.banana () () (Set.univ : Set Bool)).vertexSet,
      (((Graph.banana () () Set.univ).restrict A).deleteEdges D).toSimpleGraph.Reachable x y := by
  let K := Graph.banana () () (Set.univ : Set Bool)
  obtain ⟨F, _, tower⟩ := exists_nested_forest_certificates K ⟨(), by simp [K]⟩
  obtain ⟨size, fault⟩ := tower k
  have one : K.vertexSet.ncard = 1 := by change ({(), ()} : Set Unit).ncard = 1; simp
  rw [one] at size; simp only [Nat.sub_self, Nat.mul_zero, Nat.le_zero] at size
  refine ⟨_, (Set.ncard_eq_zero (Set.toFinite _)).mp size, ?_⟩
  intro D small x y; apply (fault D small x y).mpr
  have eq : x = y := Subtype.ext (Subsingleton.elim _ _)
  rw [eq]; exact .refl _

-- The graph is finite, but neither ambient label type is finite.
example : ∃ A : Set ℕ, A.ncard ≤ 1 ∧
    ∀ D : Set ℕ, D.encard < 1 → ∀ a b : (Graph.banana (0 : ℕ) 1 ({2, 3} : Set ℕ)).vertexSet,
      ((((Graph.banana 0 1 {2, 3}).restrict A).deleteEdges D).toSimpleGraph.Reachable a b ↔
        ((Graph.banana 0 1 {2, 3}).deleteEdges D).toSimpleGraph.Reachable a b) := by
  let K := Graph.banana (0 : ℕ) 1 ({2, 3} : Set ℕ)
  have hv : K.vertexSet.Finite := Set.toFinite ({0, 1} : Set ℕ)
  have he : K.edgeSet.Finite := Set.toFinite ({2, 3} : Set ℕ)
  let := hv.to_subtype
  let := he.to_subtype
  obtain ⟨F, _, tower⟩ := exists_nested_forest_certificates K ⟨0, by simp [K]⟩
  refine ⟨_, ?_, (tower 1).2⟩
  simpa [K, Set.ncard_pair (by decide : (0 : ℕ) ≠ 1)] using (tower 1).1

end ForestUnionCertificateTest
