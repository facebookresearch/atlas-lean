/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree

/-!
# Minimum-weight outgoing edges and minimum spanning trees

For a finite connected simple graph with real weights on its unordered edges, a minimum-weight
outgoing edge of a nonempty proper vertex set is an edge crossing the cut whose weight is no
larger than that of any other crossing edge. A minimum spanning tree is a tree on the whole
vertex set, using only edges of the original graph, that minimizes the sum of its edge weights.

Unlike the algorithm in Gallager, Humblet and Spira, these definitions allow ties and do not
require a fragment to come from a subtree of a minimum spanning tree.

## References

* R. G. Gallager, P. A. Humblet, and P. M. Spira, *A Distributed Algorithm for Minimum-Weight
  Spanning Trees*, ACM Transactions on Programming Languages and Systems 5(1), 66–77 (1983),
  §2, p. 68 (the definitions preceding Property 1).
* Robert Endre Tarjan, *Data Structures and Network Algorithms*, SIAM (1983), §6.1, p. 71.
* `Cslib.Algorithms.Lean.Prim.prim_minimum_spanningTree` uses the same comparison of finite
  edge sums for Prim's output, with weights on all unordered vertex pairs.
-/

public section

open scoped BigOperators
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
  (IsSpanningTree spanningTreeSubgraphEquiv)

namespace Cslib.Algorithms.Lean.MinimumSpanningTree

variable {V : Type*} {G : SimpleGraph V}

/-- **Minimum-weight outgoing edge.** Let `G` be a simple graph on a finite vertex type and `w`
assign a real weight to each unordered edge of `G`. The edge `e` is a minimum-weight outgoing
edge of the vertex set `S` if `G` is connected, `e` has exactly one endpoint in `S`, and
`w e ≤ w f` for every edge `f` with exactly one endpoint in `S`. In particular, `S` is nonempty
and proper: neither the empty nor the full vertex set has an outgoing edge. Weights may be
negative, and every tied minimizer qualifies. This extends the outgoing-edge notion of
Gallager, Humblet and Spira, §2, p. 68, to arbitrary vertex sets and tied weights. -/
def IsMinimumOutgoingEdge [Finite V] (w : G.edgeSet → ℝ) (S : Set V) (e : G.edgeSet) : Prop :=
  G.Connected ∧ e.val ∈ (G.between S Sᶜ).edgeSet ∧
    ∀ f : G.edgeSet, f.val ∈ (G.between S Sᶜ).edgeSet → w e ≤ w f

/-- **Minimum-weight outgoing edges by endpoints.** For a finite simple graph `G` and real edge
weights `w`, an edge with adjacent endpoints `u` and `v` is a minimum-weight outgoing edge of `S`
exactly when `G` is connected, precisely one of `u` and `v` is in `S`, and the edge is no heavier
than any adjacent pair oriented from `S` to its complement. The candidate edge can be given in
either orientation. -/
lemma isMinimumOutgoingEdge_mk_iff [Finite V] {w : G.edgeSet → ℝ} {S : Set V} {u v : V}
    (huv : G.Adj u v) :
    IsMinimumOutgoingEdge w S ⟨s(u, v), huv⟩ ↔
      G.Connected ∧ (u ∈ S ∧ v ∉ S ∨ u ∉ S ∧ v ∈ S) ∧
        ∀ (a b : V) (hab : G.Adj a b), a ∈ S → b ∉ S →
          w ⟨s(u, v), huv⟩ ≤ w ⟨s(a, b), hab⟩ := by
  have cut_iff (a b : V) (hab : G.Adj a b) :
      s(a, b) ∈ (G.between S Sᶜ).edgeSet ↔ a ∈ S ∧ b ∉ S ∨ a ∉ S ∧ b ∈ S := by
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.between_adj, Set.mem_compl_iff, hab, true_and]
  constructor
  · rintro ⟨hG, he, hmin⟩
    exact ⟨hG, (cut_iff u v huv).mp he,
      fun a b hab ha hb ↦ hmin ⟨s(a, b), hab⟩ ((cut_iff a b hab).mpr (Or.inl ⟨ha, hb⟩))⟩
  · rintro ⟨hG, he, hmin⟩
    refine ⟨hG, (cut_iff u v huv).mpr he, ?_⟩
    rintro ⟨e, heG⟩ heCut
    induction e using Sym2.ind with
    | mk a b =>
      rcases (cut_iff a b heG).mp heCut with hab | hba
      · exact hmin a b heG hab.1 hab.2
      · have hs : (⟨s(a, b), heG⟩ : G.edgeSet) = ⟨s(b, a), SimpleGraph.Adj.symm heG⟩ :=
          Subtype.ext Sym2.eq_swap
        rw [hs]
        exact hmin b a (SimpleGraph.Adj.symm heG) hba.2 hba.1

/-- **Minimum spanning tree.** For a simple graph `G` on a finite vertex type with real edge
weights `w`, a simple graph `T` on the same vertex type is a minimum spanning tree when it uses
only edges of `G`, is connected and acyclic, and its total weight is at most that of every
spanning tree of `G`. The total sums `w` once per unordered edge. Weights may be negative and
minimum spanning trees may tie. If `G` is disconnected no such `T` exists, since a connected
spanning subgraph would make `G` connected. See Gallager, Humblet and Spira, §2, p. 68, and
Tarjan, §6.1, p. 71. -/
def IsMinimumSpanningTree [Finite V] (w : G.edgeSet → ℝ) (T : SimpleGraph V) : Prop := by
  classical
  let cost (H : SimpleGraph V) :=
    ∑ e ∈ (Set.toFinite H.edgeSet).toFinset, Function.extend Subtype.val w (fun _ ↦ 0) e
  exact T ≤ G ∧ T.IsTree ∧ ∀ U : {U : G.Subgraph // IsSpanningTree U},
    cost T ≤ cost (spanningTreeSubgraphEquiv G U).val

/-- **Minimum spanning trees via graphs on the whole vertex set.** For a finite simple graph
`G` with real edge weights, a graph on the same vertices is a minimum spanning tree exactly when
it is a tree contained in `G` and its edge sum is no larger than that of every other tree
contained in `G`. The zero extension of `w` to nonedges is used only to express the sum as a
function on unordered pairs; no nonedge contributes on either side. -/
lemma isMinimumSpanningTree_iff [Finite V] {w : G.edgeSet → ℝ} {T : SimpleGraph V} : by
    classical
    exact IsMinimumSpanningTree w T ↔ T ≤ G ∧ T.IsTree ∧
      let cost (H : SimpleGraph V) :=
        ∑ e ∈ (Set.toFinite H.edgeSet).toFinset, Function.extend Subtype.val w (fun _ ↦ 0) e
      ∀ H : SimpleGraph V, H ≤ G → H.IsTree → cost T ≤ cost H := by
  classical
  constructor
  · rintro ⟨hTG, hT, hmin⟩
    refine ⟨hTG, hT, fun H hHG hH ↦ ?_⟩
    let U : {H : SimpleGraph V // H ≤ G ∧ H.IsTree} := ⟨H, hHG, hH⟩
    let cost (K : SimpleGraph V) :=
      ∑ e ∈ (Set.toFinite K.edgeSet).toFinset, Function.extend Subtype.val w (fun _ ↦ 0) e
    change cost T ≤ cost U.val
    simpa only [Equiv.apply_symm_apply] using hmin ((spanningTreeSubgraphEquiv G).symm U)
  · rintro ⟨hTG, hT, hmin⟩
    exact ⟨hTG, hT, fun U ↦
      hmin _ (spanningTreeSubgraphEquiv G U).property.1 (spanningTreeSubgraphEquiv G U).property.2⟩

end Cslib.Algorithms.Lean.MinimumSpanningTree
