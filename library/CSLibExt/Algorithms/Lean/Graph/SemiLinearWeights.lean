/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MetricTSPPrim
public import CSLibExt.Algorithms.Lean.Graph.MinimumOutgoingEdge
public import CSLibExt.Algorithms.Lean.Graph.Prim.Exchange
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Recovering a marker order from semi-linear weights

Label the markers arbitrarily by `Fin n`. The unknown permutation `rank` assigns each marker
its position on the chromosome. The path of consecutive markers is the pullback of the path
graph along `rank`. The input to Prim uses only the weights and a root, not `rank`.

We insert the path edges in order. At each step the next edge has minimum weight across the
cut separating the current prefix from the remaining markers. Cut exchange keeps all earlier
path edges, even in the presence of ties.

## References

* [Y. Wu, P. R. Bhat, T. J. Close and S. Lonardi, *Efficient and accurate construction of
  genetic linkage maps from the minimum spanning tree of a graph* (Supplementary Text S1,
  Lemma 1)][wu2008linkage] (not read; unverified).
-/

public section

open SimpleGraph
open Cslib.Algorithms.Lean.MetricTSP (completeAdjacency mem_completeAdjacency)

namespace Cslib.Algorithms.Lean.MinimumSpanningTree

variable {n : ℕ} {rank : Equiv.Perm (Fin n)} {w : Sym2 (Fin n) → ℝ}

/-- Edge weights are **semi-linear** in the marker order `rank` if an edge spanning a subinterval
weighs no more than the enclosing edge. Each unordered edge is oriented by increasing rank;
diagonal values are irrelevant. -/
@[expose] def IsSemiLinearWeight (rank : Equiv.Perm (Fin n)) (w : Sym2 (Fin n) → ℝ) : Prop :=
  ∀ ⦃a i j b⦄, rank a ≤ rank i → rank i < rank j → rank j ≤ rank b → w s(i, j) ≤ w s(a, b)

private theorem complete_mst_iff (T : SimpleGraph (Fin n)) :
    IsMinimumSpanningTree (G := ⊤) (fun e ↦ w e.val) T ↔
      T.IsTree ∧ ∀ U, U.IsTree → totalEdgeWeight w T ≤ totalEdgeWeight w U := by
  classical
  have cost (H : SimpleGraph (Fin n)) :
      (∑ e ∈ (Set.toFinite H.edgeSet).toFinset,
        Function.extend Subtype.val (fun f : (⊤ : SimpleGraph (Fin n)).edgeSet ↦ w f.val)
          (fun _ ↦ 0) e) = totalEdgeWeight w H := by
    unfold totalEdgeWeight
    refine Finset.sum_congr (by ext; simp) ?_
    intro e he
    have he' : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet :=
      edgeSet_mono (show H ≤ ⊤ from le_top) (by simpa using he)
    exact Subtype.val_injective.extend_apply _ _ ⟨e, he'⟩
  rw [isMinimumSpanningTree_iff]
  simp only [le_top, true_and, cost, forall_const]

private theorem IsSemiLinearWeight.prefix (hw : IsSemiLinearWeight rank w)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) (k : ℕ) :
    ∃ U : SimpleGraph (Fin n), U.IsTree ∧ totalEdgeWeight w U ≤ totalEdgeWeight w T ∧
      ∀ i j, (rank i).val + 1 = (rank j).val → (rank j).val ≤ k → U.Adj i j := by
  induction k with
  | zero => exact ⟨T, hT, le_rfl, fun i j hij hj ↦ by omega⟩
  | succ k ih =>
    obtain ⟨U, hU, hcost, hprev⟩ := ih
    by_cases hk : k + 1 < n
    · let i := rank.symm ⟨k, by omega⟩
      let j := rank.symm ⟨k + 1, hk⟩
      have hi : (rank i).val = k := by simp [i]
      have hj : (rank j).val = k + 1 := by simp [j]
      let S := {a | (rank a).val ≤ k}
      have light : IsLightEdge ⊤ w S i j := by
        refine ⟨hi.le, show ¬ (rank j).val ≤ k by omega, (top_adj i j).mpr ?_, ?_⟩
        · intro h
          rw [h] at hi
          omega
        · intro a b _ ha hb
          change (rank a).val ≤ k at ha
          change ¬ (rank b).val ≤ k at hb
          exact hw (by omega) (by omega) (by omega)
      -- Protect the part of the current tree internal to the prefix.
      have respects : (U.between S S).RespectsCut S := by
        intro a b hab
        rcases (between_adj.mp hab).2 with h | h <;> exact iff_of_true h.1 h.2
      obtain ⟨V, _, hV, hkeep, hle⟩ := respectedCut_exchange ⊤ U (U.between S S) w S i j
        le_top hU (between_le ..) respects light
      refine ⟨V, hV, hle.trans hcost, ?_⟩
      intro a b hab hb
      by_cases h : (rank b).val ≤ k
      · exact hkeep (Or.inl (between_adj.mpr
          ⟨hprev a b hab h, Or.inl ⟨show (rank a).val ≤ k by omega, h⟩⟩))
      · have ha' : a = i := rank.injective (Fin.ext (by omega))
        have hb' : b = j := rank.injective (Fin.ext (by omega))
        rw [ha', hb']
        exact hkeep (Or.inr ((adj_edge i j).mpr ⟨rfl, light.2.2.1.ne⟩))
    · exact ⟨U, hU, hcost, fun a b hab _ ↦ hprev a b hab (by omega)⟩

/-- **Minimum spanning tree in a semi-linear order.** For a nonempty set of markers with
real semi-linear weights, the consecutive pairs in the true order form a minimum spanning
tree of the complete graph. No strict inequality or sign constraint is needed. -/
theorem IsSemiLinearWeight.isMinimumSpanningTree (hw : IsSemiLinearWeight rank w)
    (hn : n ≠ 0) : IsMinimumSpanningTree (G := ⊤) (fun e ↦ w e.val)
      ((pathGraph n).comap rank) := by
  have ht := (Iso.comap rank (pathGraph n)).isTree_iff.mpr (isTree_pathGraph.mpr hn)
  refine (complete_mst_iff _).mpr ⟨ht, ?_⟩
  intro T hT
  obtain ⟨U, hU, hcost, hsteps⟩ := hw.prefix hT n
  have hle : (pathGraph n).comap rank ≤ U := by
    intro i j hij
    rcases pathGraph_adj.mp (show (pathGraph n).Adj (rank i) (rank j) from hij) with h | h
    · exact hsteps i j h (rank j).isLt.le
    · exact (hsteps j i h (rank i).isLt.le).symm
  rwa [(isTree_iff_minimal_connected.mp hU).eq_of_le ht.connected hle]

/-- **Optimal marker order and recovery.** With semi-linear real edge weights on the complete
marker graph, the path in the true order has least weight among all Hamiltonian paths (each
permutation gives the positions in a candidate order, with no return edge). If the minimum
spanning tree is unique, every minimum spanning tree is precisely this undirected path:
the order is recovered up to reversal.

Source: [Y. Wu, P. R. Bhat, T. J. Close and S. Lonardi, *Efficient and accurate construction
of genetic linkage maps from the minimum spanning tree of a graph* (Supplementary Text S1,
Lemma 1)][wu2008linkage] (not read; unverified). -/
theorem IsSemiLinearWeight.optimal_marker_order (hw : IsSemiLinearWeight rank w) :
    (∀ σ : Equiv.Perm (Fin n), totalEdgeWeight w ((pathGraph n).comap rank) ≤
      totalEdgeWeight w ((pathGraph n).comap σ)) ∧
    ((∃! T, IsMinimumSpanningTree (G := ⊤) (fun e ↦ w e.val) T) →
      ∀ T, IsMinimumSpanningTree (G := ⊤) (fun e ↦ w e.val) T → T = (pathGraph n).comap rank) := by
  constructor
  · intro σ
    by_cases hn : n = 0
    · subst n
      rw [Subsingleton.elim rank σ]
    exact ((complete_mst_iff _).mp (hw.isMinimumSpanningTree hn)).2 _
      ((Iso.comap σ (pathGraph n)).isTree_iff.mpr (isTree_pathGraph.mpr hn))
  · intro hu T hT
    obtain ⟨v⟩ := ((complete_mst_iff _).mp hT).1.connected.nonempty
    exact hu.unique hT (hw.isMinimumSpanningTree (Nat.ne_of_gt (Fin.pos v)))

/-- **Prim recovers the marker path in polynomial time.** If the weights are semi-linear and
the complete graph has a unique minimum spanning tree, then Prim from any root returns the
true undirected marker path. In Prim's cost model, adjacency inspections and key tests are
each bounded by `n²` and each heap event count by `20 (2n + n²) (⌊log₂(n+1)⌋ + 1) + n²`. -/
theorem IsSemiLinearWeight.prim_marker_order (hw : IsSemiLinearWeight rank w)
    (hu : ∃! T, IsMinimumSpanningTree (G := ⊤) (fun e ↦ w e.val) T) (root : Fin n) :
    let run := Prim.prim (completeAdjacency n) w root
    (fromRel fun i j : Fin n ↦ run.ret[j] = some i) = (pathGraph n).comap rank ∧
      run.time.2.1 ≤ n * n ∧ run.time.2.2 ≤ n * n ∧
      ∀ c, run.time.1 c ≤ 20 * (2 * n + n * n) * (Nat.log2 (n + 1) + 1) + n * n := by
  classical
  let D := completeAdjacency n
  have ha : (D.vertices.map (fun v ↦ (D.adjacency v).length)).sum ≤ n * n := by
    refine (List.sum_le_length_nsmul _ n ?_).trans ?_
    · intro x hx
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      exact (List.length_filter_le _ _).trans_eq List.length_finRange
    · simp [D, completeAdjacency]
  refine ⟨hw.optimal_marker_order.2 hu _ ?_, (Prim.prim_inspections D w root).trans_le ha,
    (Prim.prim_key_tests_le D w root).trans ha, fun c ↦ (Prim.prim_heap_time D w root c).trans ?_⟩
  · have : Nonempty (Fin n) := ⟨root⟩
    obtain ⟨_, ht, hmin⟩ := Prim.prim_minimum_spanningTree D ⊤ w root mem_completeAdjacency
      connected_top
    refine (complete_mst_iff _).mpr ⟨ht, fun U hU ↦ ?_⟩
    unfold totalEdgeWeight
    convert hmin U le_top hU
  · gcongr

end Cslib.Algorithms.Lean.MinimumSpanningTree
