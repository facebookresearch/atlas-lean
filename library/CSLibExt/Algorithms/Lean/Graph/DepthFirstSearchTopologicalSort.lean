/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.DepthFirstSearch
public import CSLibExt.Algorithms.Lean.Graph.TopologicalSort

import CSLibExt.Algorithms.Lean.Graph.DepthFirstSearchParenthesis

/-!
# Topological sorting by depth-first search

Let `G` be a finite directed graph given by a duplicate-free list of all its vertices and, for each
vertex, an ordered list of its out-neighbours (`DirectedAdjacency`), on a vertex type with decidable
equality and a hash function. Run the left-first depth-first search of `G` whose roots are all
vertices of `G`, in the order of the vertex list, and list the vertices from the latest finished to
the earliest finished (`DepthFirstSearch.decreasingFinishAll`). This list is a topological order of
`G` (`TopologicalSort.IsTopologicalOrder`: it lists every vertex once, and every edge goes from an
earlier to a later vertex) if and only if `G` is acyclic (`TopologicalSort.IsAcyclic`: it has no
directed cycle, a self-loop included). In particular, `G` is acyclic if and only if it has a
topological order. This is `isTopologicalOrder_decreasingFinishAll_iff_isAcyclic`, after T. H.
Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed., MIT
Press, 2009, §22.4, Theorem 22.12.

The proof follows Cormen et al. Every edge `u → v` either goes to a descendant of `u` in the
depth-first forest, which finishes no later than `u`, as the intervals of descendants nest
(Cormen et al., Corollary 22.8; `StronglyConnectedLowlink.dfsAll_treeAncestor_iff`), or goes to a
vertex discovered before `u` (`StronglyConnectedLowlink.dfsAll_edge_cases`; R. E. Tarjan,
*Depth-first search and linear graph algorithms*, SIAM J. Comput. 1(2) (1972), §4). In the second
case, if `v` is an ancestor of `u`, the tree path from `v` to `u` and the edge `u → v` form a
directed cycle (Cormen et al., Lemma 22.11: a back edge closes a cycle); otherwise, as `v` was
discovered first, the same characterisation of ancestors shows that `v` finishes before `u`. A
self-loop is a cycle, so in an acyclic graph the first case has `v ≠ u`. Conversely, along a
directed cycle the positions in a topological order would increase all the way round.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DepthFirstSearch

open TopologicalSort StronglyConnectedLowlink

universe u

/-- In a list without duplicates, the first position of a member in the reversed list and its
first position in the list add up to one less than the length. -/
private theorem idxOf_reverse_add {V : Type u} [DecidableEq V] {l : List V} (hl : l.Nodup)
    {x : V} (hx : x ∈ l) : l.reverse.idxOf x + l.idxOf x + 1 = l.length := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.reverse_cons, List.idxOf_append, List.length_cons]
      by_cases hxa : x = a
      · subst hxa
        rw [ite_eq_right (by simpa using hl.1), List.idxOf_cons_self, List.idxOf_cons_self]
        simp
      · have hxl : x ∈ l := by simpa [hxa] using hx
        rw [ite_eq_left (List.mem_reverse.mpr hxl), List.idxOf_cons_ne _ (Ne.symm hxa)]
        have := ih hl.2 hxl
        omega

/-- A walk from `v` to `u` along which `num` strictly increases, closed by an edge from `u` to `v`,
is a directed cycle, so the graph is not acyclic. -/
private theorem not_isAcyclic_of_walk {V : Type u} {adj : DirectedAdjacency V} {num : V → ℕ}
    {u v : V} (hwalk : Relation.ReflTransGen (fun x y => adj.Edge x y ∧ num x < num y) v u)
    (hclose : adj.Edge u v) : ¬ IsAcyclic adj := by
  intro hacyclic
  obtain ⟨l, hchain, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hwalk
  apply hacyclic
  refine ⟨v :: l, (directedCycleIn_iff adj adj.vertices (v :: l)).2
    ⟨List.cons_ne_nil v l, ?_, hchain.imp fun _ _ h => h.1, ?_, fun w _ => adj.vertices_complete w⟩⟩
  · have hmono : ((v :: l).map num).IsChain (· < ·) :=
      List.isChain_map_of_isChain num (fun _ _ h => h.2) hchain
    exact (List.pairwise_map.mp (List.isChain_iff_pairwise.mp hmono)).imp fun h =>
      ne_of_apply_ne num (ne_of_lt h)
  · rw [hlast]
    exact hclose

/-- A graph with a topological order is acyclic: along a directed cycle the positions in the order
would increase all the way round. -/
private theorem isAcyclic_of_isTopologicalOrder {V : Type u} [DecidableEq V]
    {adj : DirectedAdjacency V} {order : List V} (horder : IsTopologicalOrder adj order) :
    IsAcyclic adj := by
  rintro ⟨cycle, hcycle⟩
  obtain ⟨hne, -, hchain, hclose, -⟩ := (directedCycleIn_iff adj adj.vertices cycle).1 hcycle
  have hle : ∀ w ∈ cycle, order.idxOf (cycle.head hne) ≤ order.idxOf w :=
    List.IsChain.induction (fun w => order.idxOf (cycle.head hne) ≤ order.idxOf w) cycle hchain
      (fun x y hxy hx => hx.trans (horder.2.2 x y hxy).le) (fun _ => le_rfl)
  have hhead := hle _ (List.getLast_mem hne)
  have hback := horder.2.2 _ _ hclose
  omega

/-- **Reverse DFS finishing order is a topological order exactly for acyclic graphs.** Let the
vertex type have decidable equality and a hash function, and let $G$ be a finite directed graph
given by a duplicate-free list of all its vertices and, for each vertex, an ordered list of its
out-neighbours, possibly with repeated entries. Let $\pi$ be the whole-graph decreasing finish order
of $G$: the list of all vertices of $G$ in decreasing order of finishing time of the left-first
depth-first search of $G$ whose roots are all vertices of $G$, tried in the order of the vertex
list, the out-neighbours of each vertex being tried in the order of its adjacency list; both orders
are arbitrary. Then $\pi$ is a topological order of $G$, that is, it lists every vertex of $G$
exactly once and, for every edge $u \to v$ of $G$, $u$ occurs strictly before $v$ in $\pi$, if and
only if $G$ is acyclic, that is, $G$ has no directed cycle, a self-loop counting as a cycle of
length one. In particular, $G$ is acyclic if and only if it has a topological order.

Source: T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
3rd ed., MIT Press, 2009, §22.4, Theorem 22.12, and the remark there that a graph with a cycle has
no topological sort. -/
theorem isTopologicalOrder_decreasingFinishAll_iff_isAcyclic {V : Type u} [DecidableEq V]
    [Hashable V] (adj : DirectedAdjacency V) :
    (IsTopologicalOrder adj (decreasingFinishAll adj) ↔ IsAcyclic adj) ∧
      (IsAcyclic adj ↔ ∃ order, IsTopologicalOrder adj order) := by
  have hdfs : IsAcyclic adj → IsTopologicalOrder adj (decreasingFinishAll adj) := by
    intro hacyclic
    refine ⟨decreasingFinishAll_nodup adj,
      fun v => ⟨fun _ => adj.vertices_complete v, fun _ => mem_decreasingFinishAll adj v⟩, ?_⟩
    intro u v huv
    have hnodup : (dfsAll adj).postorder.Nodup := postorder_nodup adj adj.vertices
    have hmem : ∀ x, x ∈ (dfsAll adj).postorder := mem_dfsAll_postorder adj
    -- It suffices that `v` finishes before `u`.
    suffices hfin : (dfsAll adj).postorder.idxOf v < (dfsAll adj).postorder.idxOf u by
      have hu := idxOf_reverse_add hnodup (hmem u)
      have hv := idxOf_reverse_add hnodup (hmem v)
      change (dfsAll adj).postorder.reverse.idxOf u < (dfsAll adj).postorder.reverse.idxOf v
      omega
    rcases dfsAll_edge_cases adj u v huv with hanc | hpre
    · -- `v` is a descendant of `u`, so it finishes no later than `u`; and `v ≠ u`, as a self-loop
      -- would be a cycle.
      have hle := ((dfsAll_treeAncestor_iff adj u v).1 hanc).2
      have hne : (dfsAll adj).postorder.idxOf v ≠ (dfsAll adj).postorder.idxOf u := by
        intro heq
        obtain rfl := (List.idxOf_inj (hmem v)).1 heq
        exact not_isAcyclic_of_walk (num := fun _ => 0) .refl huv hacyclic
      omega
    · -- `v` was discovered before `u`. It is no ancestor of `u`, since the tree path from `v` to
      -- `u` would close a cycle with the edge `u → v`; so `v` finishes before `u`.
      have hnanc : ¬ TreeAncestor (dfsAll adj).parents v u := by
        intro hvu
        refine not_isAcyclic_of_walk (num := fun x => (dfsAll adj).preorder.idxOf x) ?_ huv
          hacyclic
        refine Relation.ReflTransGen.mono ?_ v u hvu
        intro p c hpc
        exact ⟨dfsAll_parent_edge adj c p hpc, StronglyConnectedLowlink.idxOf_lt_of_before
          (parent_before_child adj adj.vertices c p hpc) (preorder_nodup adj adj.vertices)⟩
      by_contra hge
      exact hnanc ((dfsAll_treeAncestor_iff adj v u).2 ⟨hpre.le, by omega⟩)
  exact ⟨⟨isAcyclic_of_isTopologicalOrder, hdfs⟩,
    ⟨fun hacyclic => ⟨_, hdfs hacyclic⟩, fun ⟨_, horder⟩ => isAcyclic_of_isTopologicalOrder horder⟩⟩

end Cslib.Algorithms.Lean.DepthFirstSearch
