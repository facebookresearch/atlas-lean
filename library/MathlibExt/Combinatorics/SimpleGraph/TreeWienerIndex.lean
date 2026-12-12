/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

/-!
# Computing the Wiener index of a tree by deleting edges

Every edge on the unique path between two vertices contributes one to their distance.
Counting the same incidences by edge gives the product of the two component sizes. The
pairs are unordered: there is no orientation to choose and no factor of two to remove.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-- **Distance of an unordered vertex pair.** Assign the graph distance to an unordered
pair of vertices. On a finite connected graph its sum is the Wiener index: each distinct
pair occurs once and each diagonal pair contributes zero.

Source: Zhang, Liu and Han, [§1, equation (1), p. 2](https://arxiv.org/pdf/0907.3772v1#page=2),
for the unordered-pair distance sum. -/
noncomputable def unorderedPairDist (G : SimpleGraph V) : Sym2 V → ℕ :=
  Sym2.lift ⟨G.dist, fun _ _ => dist_comm⟩

/-- **Endpoint-component product for a deleted edge.** For an unordered pair of endpoints,
remove their edge and multiply the sizes of the components containing the two endpoints.
On a tree edge these are precisely the two disjoint components of the cut. Interchanging
the endpoints does not change the product.

Source: Zhang, Liu and Han, [§2, proof of Lemma 2.2, p. 4](https://arxiv.org/pdf/0907.3772v1#page=4),
for the two endpoint-component sizes in the tree formula. -/
noncomputable def edgeCutProduct [Fintype V] (G : SimpleGraph V) (e : Sym2 V) : ℕ := by
  classical
  let side := fun a => (Finset.univ.filter fun v => (G.deleteEdges {e}).Reachable a v).card
  exact Sym2.lift ⟨fun a b => side a * side b, fun _ _ => Nat.mul_comm _ _⟩ e

open Classical in
/-- **Distance in a finite tree counts separating edges.** For two vertices, count the edges
whose removal leaves no walk between them. This count is the length of their unique path,
and is zero for a repeated vertex.

Source: Zhang, Liu and Han, [§2, proof of Lemma 2.2, p. 4](https://arxiv.org/pdf/0907.3772v1#page=4),
for the edge-cut expression for the aggregate distance. The pairwise identity is proved here. -/
theorem IsTree.dist_eq_card_filter_not_reachable [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (u v : V) :
    T.dist u v = (T.edgeFinset.filter (fun e => ¬(T.deleteEdges {e}).Reachable u v)).card := by
  obtain ⟨p, hlen⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hp := p.isPath_of_length_eq_dist hlen
  have hedge : T.edgeFinset.filter (fun e => ¬(T.deleteEdges {e}).Reachable u v) =
      p.edges.toFinset := by
    ext e
    obtain ⟨a, b⟩ := e
    simp only [Finset.mem_filter, List.mem_toFinset]
    constructor
    · exact fun h => p.mem_edges_of_not_reachable_deleteEdges h.2
    · intro he
      refine ⟨mem_edgeFinset.mpr (p.edges_subset_edgeSet he), ?_⟩
      intro hab
      obtain ⟨q, hq⟩ := reachable_deleteEdges_iff_exists_walk.mp hab
      have heq : (q.toPath : T.Walk u v) = p :=
        (hT.existsUnique_path u v).unique q.toPath.isPath hp
      exact hq (q.edges_toPath_subset_edges (heq.symm ▸ he))
  rw [hedge, List.toFinset_card_of_nodup hp.isTrail.edges_nodup, p.length_edges, hlen]

section EdgeSeparation

variable {T : SimpleGraph V} {a b : V}

/-- **Separation of an unordered pair.** The pair is separated in a graph when there is
no walk between the two vertices. Reversing the endpoints does not change separation, and
a diagonal pair is never separated.

Source: Zhang, Liu and Han, [§2, proof of Lemma 2.2, p. 4](https://arxiv.org/pdf/0907.3772v1#page=4),
for counting vertex pairs in opposite components of a tree edge cut. -/
def IsSeparatedPair (H : SimpleGraph V) : Sym2 V → Prop :=
  Sym2.lift ⟨fun x y ↦ ¬ H.Reachable x y, fun _ _ ↦ propext reachable_comm.not⟩

/-- **Separation tests the reachability of the endpoints.** The unordered pair formed from
two vertices is separated exactly when the graph has no walk from the first to the second.

Source: Zhang, Liu and Han, [§2, proof of Lemma 2.2, p. 4](https://arxiv.org/pdf/0907.3772v1#page=4),
for pairs in the two different endpoint components. -/
@[simp]
theorem isSeparatedPair_mk {H : SimpleGraph V} {x y : V} :
    H.IsSeparatedPair s(x, y) ↔ ¬ H.Reachable x y := Iff.rfl

/-- After deleting one edge, every vertex originally reachable from its first endpoint is
still reachable from one of its endpoints. -/
private theorem reachable_from_endpoint_deleteEdges {x : V} (h : T.Reachable a x) :
    let H := T.deleteEdges {s(a, b)}
    H.Reachable a x ∨ H.Reachable b x := by
  let H := T.deleteEdges {s(a, b)}
  change H.Reachable a x ∨ H.Reachable b x
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl .rfl
  | @tail u v _ huv ih =>
    by_cases he : s(u, v) = s(a, b)
    · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr .rfl
      · exact Or.inl .rfl
    · have huv' : H.Adj u v := deleteEdges_adj.mpr ⟨huv, he⟩
      exact ih.imp (·.trans huv'.reachable) (·.trans huv'.reachable)

open Classical in
/-- **Pairs separated by deleting one tree edge.** The number of separated unordered
pairs is the number of vertices reachable from one endpoint after deletion times the
number reachable from the other. Each separated pair has exactly one vertex on each side.

Source: Zhang, Liu and Han, [§2, proof of Lemma 2.2, p. 4](https://arxiv.org/pdf/0907.3772v1#page=4),
for the per-edge contribution. -/
theorem IsTree.card_separated_deleteEdges [Fintype V] (hT : T.IsTree) (hab : T.Adj a b) :
    let H := T.deleteEdges {s(a, b)}
    (Finset.univ.filter (fun p : Sym2 V ↦ H.IsSeparatedPair p)).card =
      (Finset.univ.filter (fun x ↦ H.Reachable a x)).card *
      (Finset.univ.filter (fun y ↦ H.Reachable b y)).card := by
  let H := T.deleteEdges {s(a, b)}
  have hcut : ¬ H.Reachable a b :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab)
  have hcover (x : V) : H.Reachable a x ∨ H.Reachable b x :=
    reachable_from_endpoint_deleteEdges (hT.connected.preconnected a x)
  dsimp only
  rw [← Finset.card_product]
  symm
  apply Finset.card_nbij (fun q : V × V ↦ s(q.1, q.2))
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ : H.Reachable a x ∧ H.Reachable b y := by simpa using hxy
    simpa using (fun h ↦ hcut ((hx.trans h).trans hy.symm) : ¬ H.Reachable x y)
  · rintro ⟨x, y⟩ hxy ⟨u, v⟩ huv heq
    obtain ⟨hx, _⟩ : H.Reachable a x ∧ H.Reachable b y := by simpa using hxy
    obtain ⟨_, hv⟩ : H.Reachable a u ∧ H.Reachable b v := by simpa using huv
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
    · rfl
    · exact (hcut (hx.trans hv.symm)).elim
  · rintro ⟨x, y⟩ hp
    have hxy : ¬ H.Reachable x y := by simpa using hp
    rcases hcover x with hx | hx
    · have hy := (hcover y).resolve_left fun hy ↦ hxy (hx.symm.trans hy)
      exact ⟨(x, y), by simpa using And.intro hx hy, rfl⟩
    · have hy := (hcover y).resolve_right fun hy ↦ hxy (hx.symm.trans hy)
      exact ⟨(y, x), by simpa using And.intro hy hx, Sym2.eq_swap⟩

end EdgeSeparation


/-- **Wiener’s edge-cut formula for a finite tree.** Summing the distance over unordered
vertex pairs equals summing, over tree edges, the product of the two component sizes
after deleting that edge. The vertex-pair sum includes diagonal pairs with value zero.
In a one-vertex tree, both sides are zero.

Source: Zhang, Liu and Han, [equation (1), p. 2, and proof of Lemma 2.2, p. 4](https://arxiv.org/pdf/0907.3772v1#page=4),
for the unordered distance sum and its expression using the components of each edge cut. -/
theorem IsTree.wiener_eq_sum_edgeCutProduct [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) : (∑ p : Sym2 V, T.unorderedPairDist p) =
      ∑ e ∈ T.edgeFinset, T.edgeCutProduct e := by
  classical
  let sep (p e : Sym2 V) := (T.deleteEdges {e}).IsSeparatedPair p
  have byPair (p : Sym2 V) : T.unorderedPairDist p =
      ∑ e ∈ T.edgeFinset, if sep p e then 1 else 0 := by
    obtain ⟨u, v⟩ := p
    rw [Finset.sum_boole]
    change T.dist u v =
      (T.edgeFinset.filter fun e => (T.deleteEdges {e}).IsSeparatedPair s(u, v)).card
    simp only [isSeparatedPair_mk]
    exact hT.dist_eq_card_filter_not_reachable T u v
  have byEdge (e : Sym2 V) (he : e ∈ T.edgeFinset) :
      (∑ p : Sym2 V, if sep p e then 1 else 0) = T.edgeCutProduct e := by
    obtain ⟨a, b⟩ := e
    rw [Finset.sum_boole]
    exact hT.card_separated_deleteEdges (mem_edgeFinset.mp he : T.Adj a b)
  calc
    (∑ p : Sym2 V, T.unorderedPairDist p) =
        ∑ p : Sym2 V, ∑ e ∈ T.edgeFinset, if sep p e then 1 else 0 :=
      Finset.sum_congr rfl (fun p _ => byPair p)
    _ = ∑ e ∈ T.edgeFinset, ∑ p : Sym2 V, if sep p e then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ T.edgeFinset, T.edgeCutProduct e := Finset.sum_congr rfl byEdge

end SimpleGraph
