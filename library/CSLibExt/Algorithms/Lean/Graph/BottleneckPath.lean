/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.MinimumOutgoingEdge
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Bottleneck paths in minimum spanning trees

The unique path between two vertices of a minimum spanning tree minimizes the largest
edge weight along the path. Edge weights are real and need not be distinct or nonnegative.

## Reference

* S. Har-Peled, *Geometric Approximation Algorithms*, Chapter 33, Definition 33.1.4
  and Claim 33.1.5 and its proof, <https://sarielhp.org/book/chapters/frechet.pdf>.
-/

public section

open SimpleGraph
open scoped BigOperators

namespace Cslib.Algorithms.Lean.MinimumSpanningTree

variable {V : Type*} {G T : SimpleGraph V}

/-- Extend weights on the edges of `G` to unordered vertex pairs by assigning zero to nonedges. -/
noncomputable def edgeWeight (w : G.edgeSet → ℝ) : Sym2 V → ℝ :=
  Function.extend Subtype.val w (fun _ ↦ 0)

/-- The bottleneck of a walk in `H` is the maximum weight of its edges, using the weights of
`G` and assigning weight `0` to edges of `H` that are not in `G`. The empty walk has bottleneck
`⊥`, so it is no heavier than any nonempty walk, even for negative edge weights. -/
noncomputable def walkBottleneck {H : SimpleGraph V} (w : G.edgeSet → ℝ) {u v : V}
    (p : H.Walk u v) : WithBot ℝ := by
  classical
  exact p.edges.toFinset.sup (fun e ↦ (edgeWeight w e : WithBot ℝ))

@[simp] theorem edgeWeight_apply (w : G.edgeSet → ℝ) (e : G.edgeSet) :
    edgeWeight w e.val = w e :=
  Subtype.val_injective.extend_apply w (fun _ ↦ 0) e

@[simp] theorem walkBottleneck_nil {H : SimpleGraph V} (w : G.edgeSet → ℝ) (u : V) :
    walkBottleneck w (Walk.nil : H.Walk u u) = ⊥ := by
  classical
  simp [walkBottleneck]

@[simp] theorem walkBottleneck_cons {H : SimpleGraph V} (w : G.edgeSet → ℝ) {u v t : V}
    (huv : H.Adj u v) (p : H.Walk v t) :
    walkBottleneck w (Walk.cons huv p) =
      (edgeWeight w s(u, v) : WithBot ℝ) ⊔ walkBottleneck w p := by
  classical
  simp [walkBottleneck, Finset.sup_insert]

private theorem edgeWeight_le_of_not_reachable_delete [Finite V] {w : G.edgeSet → ℝ}
    (hmin : IsMinimumSpanningTree w T) {e : Sym2 V} (he : e ∈ T.edgeSet)
    {u v : V} (huv : G.Adj u v) (hcut : ¬ (T.deleteEdges {e}).Reachable u v) :
    edgeWeight w e ≤ edgeWeight w s(u, v) := by
  classical
  obtain ⟨hTG, hT, hmin'⟩ := isMinimumSpanningTree_iff.mp hmin
  let D := T.deleteEdges {e}
  let U := D ⊔ SimpleGraph.edge u v
  have hD : D ≤ T := T.deleteEdges_le _
  have hf : s(u, v) ∉ D.edgeSet := fun h ↦ hcut (show D.Adj u v from h).reachable
  have hUG : U ≤ G := sup_le (hD.trans hTG) (by
    rw [SimpleGraph.edge_le]
    simp [huv])
  have hacyclic : U.IsAcyclic := (hT.isAcyclic.anti hD).sup_edge_of_not_reachable hcut
  have hedges : U.edgeSet = insert s(u, v) (T.edgeSet \ {e}) := by
    simp [U, D, edgeSet_sup, edgeSet_edge_of_ne huv.ne, edgeSet_deleteEdges, Set.union_comm,
      Set.singleton_union]
  let S := (Set.toFinite T.edgeSet).toFinset
  have heS : e ∈ S := by simpa [S] using he
  have hfS : s(u, v) ∉ S.erase e := by
    intro hm
    apply hf
    simpa [S, D, edgeSet_deleteEdges, and_comm] using hm
  have hUedges : (Set.toFinite U.edgeSet).toFinset = insert s(u, v) (S.erase e) := by
    ext a
    simp [hedges, S, and_comm]
  have hcard : U.edgeSet.ncard = T.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card U.edgeSet, Set.ncard_eq_toFinset_card T.edgeSet, hUedges]
    exact (Finset.card_insert_of_notMem hfS).trans (Finset.card_erase_add_one heS)
  have hU : U.IsTree := isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr
    ⟨hacyclic, hcard ▸ hT.ncard_edgeSet_add_one⟩
  have hcost := hmin' U hUG hU
  change (∑ a ∈ S, edgeWeight w a) ≤ ∑ a ∈ (Set.toFinite U.edgeSet).toFinset, edgeWeight w a
    at hcost
  rw [hUedges, Finset.sum_insert hfS, ← Finset.sum_erase_add _ _ heS] at hcost
  linarith

private theorem not_reachable_delete_of_mem_path (hT : T.IsTree) {s t : V}
    {p : T.Walk s t} (hp : p.IsPath) {e : Sym2 V} (he : e ∈ p.edges) :
    ¬ (T.deleteEdges {e}).Reachable s t := by
  intro h
  obtain ⟨q, hq⟩ := h.exists_isPath
  have hle := T.deleteEdges_le ({e} : Set (Sym2 V))
  obtain ⟨r, _, hr⟩ := hT.existsUnique_path s t
  have heq : q.mapLe hle = p := (hr _ (hq.mapLe hle)).trans (hr _ hp).symm
  have hqe : e ∈ q.edges := by
    rw [← q.edges_mapLe_eq_edges hle, heq]
    exact he
  simpa [edgeSet_deleteEdges] using q.edges_subset_edgeSet hqe

private theorem exists_crossing_edge {D : SimpleGraph V} {s t : V} (q : G.Walk s t)
    (h : ¬ D.Reachable s t) :
    ∃ a b, G.Adj a b ∧ s(a, b) ∈ q.edges ∧ ¬ D.Reachable a b := by
  induction q with
  | nil => exact (h .rfl).elim
  | @cons u v t huv q ih =>
    by_cases huv' : D.Reachable u v
    · obtain ⟨a, b, hab, he, hcut⟩ := ih fun hvt ↦ h (huv'.trans hvt)
      exact ⟨a, b, hab, List.mem_cons_of_mem _ he, hcut⟩
    · exact ⟨u, v, huv, by simp, huv'⟩

/-- **Minimum spanning tree paths minimize the maximum edge weight.** For a minimum spanning
 tree of a finite simple graph with real edge weights, the unique tree path between any two
 vertices has bottleneck no larger than that of any walk in the ambient graph between the
 same vertices. This includes ties and negative weights. -/
theorem walkBottleneck_minimum_spanning_tree [Finite V] {w : G.edgeSet → ℝ}
    (hmin : IsMinimumSpanningTree w T) {s t : V} {p : T.Walk s t} (hp : p.IsPath)
    (q : G.Walk s t) : walkBottleneck w p ≤ walkBottleneck w q := by
  classical
  have hT := (isMinimumSpanningTree_iff.mp hmin).2.1
  unfold walkBottleneck
  refine Finset.sup_le fun e he ↦ ?_
  have he' : e ∈ p.edges := List.mem_toFinset.mp he
  obtain ⟨u, v, huv, hf, hcut⟩ := exists_crossing_edge q
    (not_reachable_delete_of_mem_path hT hp he')
  have hle := edgeWeight_le_of_not_reachable_delete hmin (p.edges_subset_edgeSet he') huv hcut
  exact (WithBot.coe_le_coe.mpr hle).trans
    (Finset.le_sup (f := fun a : Sym2 V ↦ (edgeWeight w a : WithBot ℝ))
      (List.mem_toFinset.mpr hf))

/-- A walk has bottleneck at most `r` exactly when every edge on the walk has weight at most
`r`. This also holds when the walk is empty. -/
theorem walkBottleneck_le_iff {H : SimpleGraph V} (w : G.edgeSet → ℝ) {s t : V}
    (p : H.Walk s t) (r : ℝ) :
    walkBottleneck w p ≤ (r : WithBot ℝ) ↔ ∀ e ∈ p.edges, edgeWeight w e ≤ r := by
  classical
  simp [walkBottleneck, Finset.sup_le_iff]

/-- Keep precisely the edges of `H` with weight at most `r`, using the weights of `G`
and assigning weight `0` to edges outside `G`. -/
def weightAtMost (H : SimpleGraph V) (w : G.edgeSet → ℝ) (r : ℝ) : SimpleGraph V :=
  fromEdgeSet {e | e ∈ H.edgeSet ∧ edgeWeight w e ≤ r}

@[simp] theorem mem_edgeSet_weightAtMost {H : SimpleGraph V} {w : G.edgeSet → ℝ} {r : ℝ}
    {e : Sym2 V} : e ∈ (weightAtMost H w r).edgeSet ↔
      e ∈ H.edgeSet ∧ edgeWeight w e ≤ r := by
  rw [weightAtMost, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq]
  exact ⟨And.left, fun h ↦ ⟨h, fun hdiag ↦ H.not_isDiag_of_mem_edgeSet h.1 hdiag⟩⟩

private theorem weightAtMost_le (H : SimpleGraph V) (w : G.edgeSet → ℝ) (r : ℝ) :
    weightAtMost H w r ≤ H :=
  edgeSet_subset_edgeSet.mp fun _ he ↦ (mem_edgeSet_weightAtMost.mp he).1

/-- **A minimum spanning tree preserves threshold reachability.** Retaining only edges of
weight at most `r` gives the same reachable vertex pairs in the minimum spanning tree as in
the original graph. In particular, a path with all edge weights at most `r` can be found in
one graph exactly when it can be found in the other. -/
theorem reachable_weightAtMost_iff [Finite V] {w : G.edgeSet → ℝ}
    (hmin : IsMinimumSpanningTree w T) (s t : V) (r : ℝ) :
    (weightAtMost T w r).Reachable s t ↔ (weightAtMost G w r).Reachable s t := by
  obtain ⟨hTG, hT, _⟩ := isMinimumSpanningTree_iff.mp hmin
  constructor
  · exact Reachable.mono (fromEdgeSet_mono fun _ he ↦ ⟨edgeSet_mono hTG he.1, he.2⟩)
  · rintro ⟨q⟩
    have hle := weightAtMost_le G w r
    let q' := q.mapLe hle
    have hq : walkBottleneck w q' ≤ (r : WithBot ℝ) := by
      apply (walkBottleneck_le_iff w q' r).mpr
      intro e he
      have he' : e ∈ q.edges := by simpa [q', q.edges_mapLe_eq_edges hle] using he
      exact (mem_edgeSet_weightAtMost.mp (q.edges_subset_edgeSet he')).2
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path s t
    have hpb := (walkBottleneck_minimum_spanning_tree hmin hp q').trans hq
    exact ⟨p.transfer _ fun e he ↦ mem_edgeSet_weightAtMost.mpr
      ⟨p.edges_subset_edgeSet he, (walkBottleneck_le_iff w p r).mp hpb e he⟩⟩

end Cslib.Algorithms.Lean.MinimumSpanningTree
