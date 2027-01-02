/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.Hasse
import MathlibExt.GraphTheory.SpanningTreeThresholdOWR12861Problem009

/-!
# Spanning paths and binary trees in random graphs

The theorem is applied to two families of spanning trees, paths (maximum degree `2`) and
heap-ordered binary trees (maximum degree `3`), at both ends of the threshold.
-/

namespace MathlibExtTest.GraphTheory.SpanningTreeThresholdOWR12861Problem009

open Filter
open MathlibExt.GraphTheory.SpanningTreeThresholdOWR12861Problem009Wanted

/-- The heap-ordered binary tree: vertex `i ≥ 1` hangs from `(i - 1) / 2`. -/
private def heapTree (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => i.val = 2 * j.val + 1 ∨ i.val = 2 * j.val + 2

private lemma heapTree_adj {n : ℕ} {i j : Fin n} : (heapTree n).Adj i j ↔
    (i.val = 2 * j.val + 1 ∨ i.val = 2 * j.val + 2) ∨
      (j.val = 2 * i.val + 1 ∨ j.val = 2 * i.val + 2) := by
  simp only [heapTree, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  omega

/-- Edges correspond to the vertices other than the root, so the heap tree is a tree. -/
private lemma heapTree_isTree (n : ℕ) (hn : 0 < n) : (heapTree n).IsTree := by
  classical
  have hreach : ∀ m (i : Fin n), i.val = m → (heapTree n).Reachable i ⟨0, hn⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rintro i rfl
      by_cases h : i.val = 0
      · rw [show i = ⟨0, hn⟩ from Fin.ext h]
      · let j : Fin n := ⟨(i.val - 1) / 2, by omega⟩
        have hj : j.val = (i.val - 1) / 2 := rfl
        have hadj : (heapTree n).Adj i j := heapTree_adj.2 (by omega)
        exact hadj.reachable.trans (ih j.val (by omega) j rfl)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconn : (heapTree n).Connected :=
    ⟨fun i j => (hreach _ i rfl).trans (hreach _ j rfl).symm⟩
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨hconn, le_antisymm ?_ ?_⟩
  · -- at most one edge for each vertex other than the root
    have hsurj : (heapTree n).edgeSet ⊆
        (fun i : Fin n => s(i, (⟨(i.val - 1) / 2, by omega⟩ : Fin n))) '' {i | i.val ≠ 0} := by
      intro e he
      induction e using Sym2.ind with
      | _ i j =>
        rw [SimpleGraph.mem_edgeSet, heapTree_adj] at he
        rcases he with he | he
        · exact ⟨i, by simp only [Set.mem_ofPred_eq]; omega,
            congrArg (fun x => s(i, x)) (Fin.ext (show (i.val - 1) / 2 = j.val by omega))⟩
        · have hij : (⟨(j.val - 1) / 2, by omega⟩ : Fin n) = i :=
            Fin.ext (show (j.val - 1) / 2 = i.val by omega)
          exact ⟨j, by simp only [Set.mem_ofPred_eq]; omega, by simp only [hij, Sym2.eq_swap]⟩
    have h1 : Nat.card (heapTree n).edgeSet ≤ {i : Fin n | i.val ≠ 0}.ncard :=
      (Set.ncard_le_ncard hsurj (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    have h2 : {i : Fin n | i.val ≠ 0} = {⟨0, hn⟩}ᶜ := by
      ext i
      simp [Fin.ext_iff]
    rw [h2, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin] at h1
    rw [Nat.card_fin]
    omega
  · exact hconn.card_vert_le_card_edgeSet_add_one

open Classical in
private lemma heapTree_degree {n : ℕ} (i : Fin n) : (heapTree n).degree i ≤ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hinj : Set.InjOn (fun j : Fin n => j.val) ((heapTree n).neighborFinset i : Set (Fin n)) :=
    fun _ _ _ _ h => Fin.ext h
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card (t := {(i.val - 1) / 2, 2 * i.val + 1, 2 * i.val + 2}) ?_).trans
    Finset.card_le_three
  intro m hm
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
  rw [SimpleGraph.mem_neighborFinset, heapTree_adj] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

open Classical in
private lemma pathGraph_degree {n : ℕ} (i : Fin n) : (SimpleGraph.pathGraph n).degree i ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hinj : Set.InjOn (fun j : Fin n => j.val)
      ((SimpleGraph.pathGraph n).neighborFinset i : Set (Fin n)) := fun _ _ _ _ h => Fin.ext h
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card (t := {i.val - 1, i.val + 1}) ?_).trans Finset.card_le_two
  intro m hm
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Paths and binary trees, at both ends of the threshold: below it neither is likely to appear,
above it one random graph is likely to contain both. -/
example : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ N : ℕ, ∀ n ≥ N,
    (SimpleGraph.binomialRandom (Fin n) (logEdgeProb c n)).real
        {G | (SimpleGraph.pathGraph n).IsContained G ∨ (heapTree n).IsContained G} < 1 / 100 ∧
    99 / 100 < (SimpleGraph.binomialRandom (Fin n) (logEdgeProb C n)).real
        {G | (SimpleGraph.pathGraph n).IsContained G ∧ (heapTree n).IsContained G} := by
  classical
  obtain ⟨c, C, hc, hcC, hlo, hhi⟩ := boundedDegreeTreeThreshold_holds 3
  have hlow := (tendsto_order.mp hlo).2 (1 / 100) (by norm_num)
  have hhigh := (tendsto_order.mp hhi).1 (99 / 100) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hlow.and hhigh).and (eventually_gt_atTop 0))
  refine ⟨c, C, hc, hcC, N, fun n hn => ?_⟩
  obtain ⟨⟨h1, h2⟩, h0⟩ := hN n hn
  have hpath := SimpleGraph.isTree_pathGraph.2 h0.ne'
  have hheap := heapTree_isTree n h0
  constructor
  · refine (MeasureTheory.measureReal_mono ?_).trans_lt h1
    rintro G (hG | hG)
    · exact ⟨_, hpath, fun v => by convert (pathGraph_degree v).trans (Nat.le_succ 2), hG⟩
    · exact ⟨_, hheap, fun v => by convert heapTree_degree v, hG⟩
  · refine h2.trans_le (MeasureTheory.measureReal_mono fun G hG => ⟨?_, ?_⟩)
    · exact hG _ hpath fun v => by convert (pathGraph_degree v).trans (Nat.le_succ 2)
    · exact hG _ hheap fun v => by convert heapTree_degree v

/-- For `Δ = 2`: Hamilton paths have a threshold of order `log n / n`. -/
example : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
    Tendsto (fun n : ℕ => (SimpleGraph.binomialRandom (Fin n) (logEdgeProb c n)).real
      {G | (SimpleGraph.pathGraph n).IsContained G}) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => (SimpleGraph.binomialRandom (Fin n) (logEdgeProb C n)).real
      {G | (SimpleGraph.pathGraph n).IsContained G}) atTop (nhds 1) := by
  classical
  obtain ⟨c, C, hc, hcC, hlo, hhi⟩ := boundedDegreeTreeThreshold_holds 2
  refine ⟨c, C, hc, hcC, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlo
      (Eventually.of_forall fun n => MeasureTheory.measureReal_nonneg) ?_
    filter_upwards [eventually_gt_atTop 0] with n h0
    exact MeasureTheory.measureReal_mono fun G hG =>
      ⟨_, SimpleGraph.isTree_pathGraph.2 h0.ne', fun v => by convert pathGraph_degree v, hG⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hhi tendsto_const_nhds ?_
      (Eventually.of_forall fun n => MeasureTheory.measureReal_le_one)
    filter_upwards [eventually_gt_atTop 0] with n h0
    exact MeasureTheory.measureReal_mono fun G hG =>
      hG _ (SimpleGraph.isTree_pathGraph.2 h0.ne') fun v => by convert pathGraph_degree v

end MathlibExtTest.GraphTheory.SpanningTreeThresholdOWR12861Problem009
