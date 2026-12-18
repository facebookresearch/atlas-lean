/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.MinimumDegreeSelection
import Mathlib.Tactic.FinCases

/-!
# Tests for minimum-degree selection

The four-vertex directed path and its bidirected version have two recorded picks.
The tests apply the optimality bound at both picks, check the component bound and a
nonzero matching number, distinguish the two no-leaf counts, and compute the merges,
no-leaf counts and level optima of concrete one-level histories before checking both bounds.

## Main results

`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.network`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.component`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.vertex`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.graph`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.double`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.residual`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.vertex_val`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.graph_adj`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.graph_neighbors`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.double_eq`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.residual_neighbors`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.graph_degree`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.residual_degree`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.pathRound`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.path_steps`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.component_bounds`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.directed_steps`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.bidirected_steps`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.two_merges`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.path_component_bound`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.path_noLeaf`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.path_matching_lower`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.network_adj`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.network_neighbors`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.network_double`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.network_residual_neighbors`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.network_degree`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.network_residual_degree`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.networkRound`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.network_merges`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.network_noLeaf`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.network_matching`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.pathHistory`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.path_history_counts`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.path_history_bounds`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.directed_history_bounds`,
`DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection.bidirected_history_bounds`.
provide the networks, component vertices, adjacency and degree calculations, complete rounds,
and checks described above. All declarations are private.

Source: F. Ay, M. Dang and T. Kahveci, "Metabolic network alignment in large scale by
network compression", BMC Bioinformatics 13, Suppl. 3 (2012), S2, Methods,
"Minimum degree selection (MDS) method", Lemmas 1–2 and Theorem 1,
"Optimality analysis for MDS", https://doi.org/10.1186/1471-2105-13-s3-s2,
PMCID PMC3402922.
-/

open SimpleGraph Cslib.Combinatorics.MinimumDegree MathlibExt.Combinatorics.Matching
open WantedExt.Biology.MinimumDegreeSelectionWanted

namespace DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection

private def network (both : Bool) (a b : Fin 4) : Prop :=
  a.val + 1 = b.val ∨ both = true ∧ b.val + 1 = a.val

private def component (both : Bool) := (neighbors (network both) id).connectedComponentMk 0

private def vertex (both : Bool) (n : Fin 4) : (component both).supp := by
  refine ⟨n, ?_⟩
  have edge01 : (neighbors (network both) id).Adj 0 1 := by simp [neighbors, blockArc, network]
  have edge12 : (neighbors (network both) id).Adj 1 2 := by simp [neighbors, blockArc, network]
  have edge23 : (neighbors (network both) id).Adj 2 3 := by simp [neighbors, blockArc, network]
  apply ConnectedComponent.sound
  fin_cases n
  · exact Reachable.rfl
  · exact edge01.reachable.symm
  · exact (edge01.reachable.trans edge12.reachable).symm
  · exact ((edge01.reachable.trans edge12.reachable).trans edge23.reachable).symm

private def graph (both : Bool) := (component both).toSimpleGraph

private def double (both : Bool) := (bidirected (network both) id).induce (component both).supp

private def residual (both : Bool) := afterPair (graph both) (vertex both 0) (vertex both 1)

private theorem vertex_val (both : Bool) (n : Fin 4) : (vertex both n).val = n := rfl

private theorem graph_adj (both : Bool) (x y : (component both).supp) :
    (graph both).Adj x y ↔ x.val.val + 1 = y.val.val ∨ y.val.val + 1 = x.val.val := by
  change (x.val ≠ y.val ∧ (blockArc (network both) id x.val y.val ∨
    blockArc (network both) id y.val x.val)) ↔ _
  constructor
  · rintro ⟨_, arc | arc⟩
    · obtain ⟨_, i, j, hi, hj, edge⟩ := arc
      change i = x.val at hi
      change j = y.val at hj
      subst i j
      rcases edge with edge | ⟨_, edge⟩ <;> omega
    · obtain ⟨_, i, j, hi, hj, edge⟩ := arc
      change i = y.val at hi
      change j = x.val at hj
      subst i j
      rcases edge with edge | ⟨_, edge⟩ <;> omega
  · intro edge
    have ne : x.val ≠ y.val := by
      intro eq
      have := congrArg Fin.val eq
      omega
    refine ⟨ne, ?_⟩
    rcases edge with edge | edge
    · exact .inl ⟨ne, x.val, y.val, rfl, rfl, .inl edge⟩
    · exact .inr ⟨ne.symm, y.val, x.val, rfl, rfl, .inl edge⟩

private theorem graph_neighbors (both : Bool) (n : Fin 4) :
    (graph both).neighborSet (vertex both n) =
      if n = 0 then {vertex both 1} else if n = 1 then {vertex both 0, vertex both 2}
      else if n = 2 then {vertex both 1, vertex both 3} else {vertex both 2} := by
  ext ⟨x, hx⟩
  fin_cases n <;> fin_cases x <;>
    simp [SimpleGraph.mem_neighborSet, graph_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Subtype.ext_iff, vertex_val]

private theorem double_eq (both : Bool) : double both = if both then graph both else ⊥ := by
  ext x y
  change (x.val ≠ y.val ∧ ((blockArc (network both) id x.val y.val ∧
    blockArc (network both) id y.val x.val) ∨ (blockArc (network both) id y.val x.val ∧
    blockArc (network both) id x.val y.val))) ↔ _
  cases both <;> simp [blockArc, network, graph_adj, Fin.ne_iff_vne] <;> omega

private theorem residual_neighbors (both : Bool) (n : Fin 4) :
    (residual both).neighborSet (vertex both n) =
      if n = 2 then {vertex both 3} else if n = 3 then {vertex both 2} else ∅ := by
  ext ⟨x, hx⟩
  change (afterPair (graph both) (vertex both 0) (vertex both 1)).Adj (vertex both n) ⟨x, hx⟩ ↔ _
  rw [afterPair_adj]
  fin_cases n <;> fin_cases x <;>
    simp [graph_adj, Subtype.ext_iff, vertex_val]

private theorem graph_degree (both : Bool) (n : Fin 4) :
    arcDegree (double both) (graph both) (vertex both n) =
      (if both then 2 else 1) * (if n = 0 ∨ n = 3 then 1 else 2) := by
  rw [arcDegree, double_eq]
  cases both
  · simp only [Bool.false_eq_true, ↓reduceIte, inf_bot_eq]
    rw [SimpleGraph.neighborSet_bot, Set.ncard_empty, Nat.add_zero]
    rw [graph_neighbors false n]
    fin_cases n <;> simp [Subtype.ext_iff, vertex_val]
  · simp only [↓reduceIte, inf_idem]
    rw [graph_neighbors]
    fin_cases n <;> simp [Subtype.ext_iff, vertex_val]

private theorem residual_degree (both : Bool) (n : Fin 4) :
    arcDegree (double both) (residual both) (vertex both n) =
      if n = 2 ∨ n = 3 then (if both then 2 else 1) else 0 := by
  have inf_eq : residual both ⊓ graph both = residual both :=
    inf_eq_left.mpr ((graph both).deleteEdges_le _)
  rw [arcDegree, double_eq]
  cases both
  · simp only [Bool.false_eq_true, ↓reduceIte, inf_bot_eq]
    rw [SimpleGraph.neighborSet_bot, Set.ncard_empty, Nat.add_zero]
    rw [residual_neighbors]
    fin_cases n <;> simp
  · simp only [↓reduceIte]
    rw [inf_eq, residual_neighbors]
    fin_cases n <;> simp

private def pathRound (both : Bool) : Round (double both) (graph both) := by
  refine .pick (a := vertex both 0) (b := vertex both 1) ?_ ?_
    (.pick (a := vertex both 2) (b := vertex both 3) ?_ ?_ (.done ?_))
  · exact (graph_adj both _ _).mpr (.inl rfl)
  · intro x _
    have hx : x = vertex both x.val := Subtype.ext (vertex_val both x.val).symm
    rw [hx, graph_degree, graph_degree]
    rcases x with ⟨n, hn⟩
    fin_cases n <;> cases both <;> simp
  · rw [afterPair_adj, graph_adj]
    simp [Subtype.ext_iff, vertex_val]
  · intro x nonempty
    have hx : x = vertex both x.val := Subtype.ext (vertex_val both x.val).symm
    change ((residual both).neighborSet x).Nonempty at nonempty
    rw [hx, residual_neighbors] at nonempty
    change arcDegree (double both) (residual both) (vertex both 2) ≤
      arcDegree (double both) (residual both) x
    rw [hx, residual_degree, residual_degree]
    rcases x with ⟨n, hn⟩
    fin_cases n <;> cases both <;> simp_all
  · ext ⟨x, hx⟩ ⟨y, hy⟩
    change (afterPair (afterPair (graph both) (vertex both 0) (vertex both 1))
      (vertex both 2) (vertex both 3)).Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔ False
    rw [afterPair_adj, afterPair_adj, graph_adj]
    fin_cases x <;> fin_cases y <;> simp [Subtype.ext_iff, vertex_val]

private theorem path_steps (both : Bool) :
    roundSteps (pathRound both) =
      [(graph both, vertex both 0, vertex both 1),
        (residual both, vertex both 2, vertex both 3)] := rfl

private theorem component_bounds (both : Bool) :
    (∀ (H : SimpleGraph (component both).supp) (a b : (component both).supp),
      (H, a, b) ∈ roundSteps (pathRound both) →
      (∃ v, arcDegree (double both) H v = 1) →
      matchingNum H = 1 + matchingNum (afterPair H a b)) ∧
    (∀ (H : SimpleGraph (component both).supp) (a b : (component both).supp),
      (H, a, b) ∈ roundSteps (pathRound both) →
      1 < arcDegree (double both) H a →
      matchingNum H ≤ 2 + matchingNum (afterPair H a b)) ∧
    matchingNum (graph both) ≤ 2 * (pathRound both).merges := by
  obtain ⟨V, f, ⟨h⟩⟩ := History.exists_history (network both) 1
  exact (minimumDegreeSelection_optimalityBound (network both) 1 (by decide) f h).1
    ⟨0, by decide⟩ (Fin 4) id .start (component both) (pathRound both)

private theorem directed_steps :
    matchingNum (graph false) = 1 + matchingNum (residual false) ∧
    matchingNum (residual false) = 1 + matchingNum
      (afterPair (residual false) (vertex false 2) (vertex false 3)) := by
  constructor
  · exact (component_bounds false).1 _ _ _ (by simp [path_steps])
      ⟨vertex false 0, by simp [graph_degree]⟩
  · exact (component_bounds false).1 _ _ _ (by simp [path_steps])
      ⟨vertex false 2, by simp [residual_degree]⟩

private theorem bidirected_steps :
    matchingNum (graph true) ≤ 2 + matchingNum (residual true) ∧
    matchingNum (residual true) ≤ 2 + matchingNum
      (afterPair (residual true) (vertex true 2) (vertex true 3)) := by
  constructor
  · exact (component_bounds true).2.1 _ _ _ (by simp [path_steps])
      (by simp [graph_degree])
  · exact (component_bounds true).2.1 _ _ _ (by simp [path_steps])
      (by simp [residual_degree])

private theorem two_merges (both : Bool) : (pathRound both).merges = 2 := rfl

private theorem path_component_bound (both : Bool) : matchingNum (graph both) ≤ 4 := by
  simpa [two_merges] using (component_bounds both).2.2

private theorem path_noLeaf (both : Bool) :
    (pathRound both).noLeaf = if both then 2 else 0 := by
  change (0 + if arcDegree (double both) (residual both) (vertex both 2) = 1 then 0 else 1) +
    (if arcDegree (double both) (graph both) (vertex both 0) = 1 then 0 else 1) = _
  rw [residual_degree, graph_degree]
  cases both <;> rfl

private theorem path_matching_lower (both : Bool) : 2 ≤ matchingNum (graph both) := by
  have lower := ncard_le_matchingNum (pathRound both).isMatching
  simpa [(pathRound both).ncard_selected, two_merges] using lower

private theorem network_adj (both : Bool) (x y : Fin 4) :
    (neighbors (network both) id).Adj x y ↔ x.val + 1 = y.val ∨ y.val + 1 = x.val :=
  graph_adj both (vertex both x) (vertex both y)

private theorem network_neighbors (both : Bool) (n : Fin 4) :
    (neighbors (network both) id).neighborSet n =
      if n = 0 then {1} else if n = 1 then {0, 2}
      else if n = 2 then {1, 3} else {2} := by
  ext x
  fin_cases n <;> fin_cases x <;> simp [SimpleGraph.mem_neighborSet, network_adj]

private theorem network_double (both : Bool) :
    bidirected (network both) id = if both then neighbors (network both) id else ⊥ := by
  ext x y
  change (x ≠ y ∧ ((blockArc (network both) id x y ∧ blockArc (network both) id y x) ∨
    (blockArc (network both) id y x ∧ blockArc (network both) id x y))) ↔ _
  cases both <;> simp [blockArc, network, network_adj, Fin.ne_iff_vne] <;> omega

private theorem network_residual_neighbors (both : Bool) (n : Fin 4) :
    (afterPair (neighbors (network both) id) 0 1).neighborSet n =
      if n = 2 then {3} else if n = 3 then {2} else ∅ := by
  ext x
  rw [SimpleGraph.mem_neighborSet, afterPair_adj]
  fin_cases n <;> fin_cases x <;> simp [network_adj]

private theorem network_degree (both : Bool) (n : Fin 4) :
    arcDegree (bidirected (network both) id) (neighbors (network both) id) n =
      (if both then 2 else 1) * (if n = 0 ∨ n = 3 then 1 else 2) := by
  rw [arcDegree, network_double]
  cases both
  · simp only [Bool.false_eq_true, ↓reduceIte, inf_bot_eq]
    rw [SimpleGraph.neighborSet_bot, Set.ncard_empty, Nat.add_zero, network_neighbors]
    fin_cases n <;> simp
  · simp only [↓reduceIte, inf_idem]
    rw [network_neighbors]
    fin_cases n <;> simp

private theorem network_residual_degree (both : Bool) (n : Fin 4) :
    arcDegree (bidirected (network both) id) (afterPair (neighbors (network both) id) 0 1) n =
      if n = 2 ∨ n = 3 then (if both then 2 else 1) else 0 := by
  have inf_eq : afterPair (neighbors (network both) id) 0 1 ⊓ neighbors (network both) id =
      afterPair (neighbors (network both) id) 0 1 :=
    inf_eq_left.mpr ((neighbors (network both) id).deleteEdges_le _)
  rw [arcDegree, network_double]
  cases both
  · simp only [Bool.false_eq_true, ↓reduceIte, inf_bot_eq]
    rw [SimpleGraph.neighborSet_bot, Set.ncard_empty, Nat.add_zero, network_residual_neighbors]
    fin_cases n <;> simp
  · simp only [↓reduceIte]
    rw [inf_eq, network_residual_neighbors]
    fin_cases n <;> simp

private def networkRound (both : Bool) :
    Round (bidirected (network both) id) (neighbors (network both) id) := by
  refine .pick (a := 0) (b := 1) ?_ ?_ (.pick (a := 2) (b := 3) ?_ ?_ (.done ?_))
  · exact (network_adj both _ _).mpr (.inl rfl)
  · intro x _
    rw [network_degree, network_degree]
    fin_cases x <;> cases both <;> simp
  · rw [afterPair_adj, network_adj]
    simp
  · intro x nonempty
    change ((afterPair (neighbors (network both) id) 0 1).neighborSet x).Nonempty at nonempty
    rw [network_residual_neighbors] at nonempty
    rw [network_residual_degree, network_residual_degree]
    fin_cases x <;> cases both <;> simp_all
  · ext x y
    change (afterPair (afterPair (neighbors (network both) id) 0 1) 2 3).Adj x y ↔ False
    rw [afterPair_adj, afterPair_adj, network_adj]
    fin_cases x <;> fin_cases y <;> simp

private theorem network_merges (both : Bool) : (networkRound both).merges = 2 := rfl

private theorem network_noLeaf (both : Bool) :
    (networkRound both).noLeaf = if both then 2 else 0 := by
  change (0 + if arcDegree (bidirected (network both) id)
    (afterPair (neighbors (network both) id) 0 1) 2 = 1 then 0 else 1) +
    (if arcDegree (bidirected (network both) id) (neighbors (network both) id) 0 = 1
      then 0 else 1) = _
  rw [network_residual_degree, network_degree]
  cases both <;> rfl

private theorem network_matching (both : Bool) : matchingNum (neighbors (network both) id) = 2 := by
  have eq : neighbors (network both) id = neighbors (network false) id := by
    ext x y
    rw [network_adj, network_adj]
  have maximum := (networkRound false).maximum_of_noLeaf_eq_zero (by simp [network_noLeaf])
  rw [eq, ← maximum.ncard_eq_matchingNum, Round.ncard_selected, network_merges]

private def pathHistory (both : Bool) :
    History (network both) 1 (Quotient.mk (History.pairSetoid (networkRound both)) ∘ id) :=
  History.next .start (networkRound both)

private theorem path_history_counts (both : Bool) :
    (pathHistory both).merges = 2 ∧
      (pathHistory both).noLeaf = (if both then 2 else 0) ∧
      (pathHistory both).levelOpt = 2 := by
  refine ⟨rfl, ?_, ?_⟩
  · change 0 + (networkRound both).noLeaf = _
    simp [network_noLeaf]
  · change 0 + matchingNum (neighbors (network both) id) = 2
    simp [network_matching]

private theorem path_history_bounds (both : Bool) :
    2 ≤ (if both then 2 else 0) + 2 ∧
      2 ≤ min (2 * 2) ((if both then 2 else 0) + 2) := by
  have bounds := (minimumDegreeSelection_optimalityBound (network both) 1 (by decide)
    _ (pathHistory both)).2
  simpa only [(path_history_counts both).1, (path_history_counts both).2.1,
    (path_history_counts both).2.2] using bounds

private theorem directed_history_bounds : 2 ≤ 2 ∧ 2 ≤ min 4 2 := by
  exact path_history_bounds false

private theorem bidirected_history_bounds : 2 ≤ 4 ∧ 2 ≤ min 4 4 := by
  exact path_history_bounds true

end DomainsTest.Biology.ComputationalBiology.MinimumDegreeSelection
