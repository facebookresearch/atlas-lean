/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeTelephoneBroadcast.Rounds
public import CSLibExt.Algorithms.Lean.Graph.BreadthFirstSearch.Parents
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Minimum telephone broadcast time on an undirected tree

The input is the graph instance and a source, not a precomputed child ordering. Breadth-first
search orients the tree. A bottom-up pass orders children by decreasing remaining time and a
top-down pass reconstructs the calls. On a nontree the checked solver returns no tree schedule.
-/

public section

namespace Cslib.Algorithms.Lean.TreeTelephoneBroadcast

open Finset SimpleGraph BreadthFirstSearch
open MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime

variable {n : ℕ}

private def parentGraph (T : Rooting n) : SimpleGraph (Fin n) :=
  fromRel (fun x y => x ≠ T.root ∧ T.parent x = y)

private theorem parentFits (T : Rooting n) : Fits T (parentGraph T) := by
  intro u v; rw [parentGraph,fromRel_adj]; constructor
  · exact And.right
  · intro h; refine ⟨?_,h⟩; rintro rfl
    obtain ⟨ne,e⟩ := h.elim id id; have := T.lower u ne; rw [e] at this; omega

private theorem parentConnected (T : Rooting n) : (parentGraph T).Connected := by
  refine ((parentGraph T).connected_iff_exists_forall_reachable).mpr ⟨T.root,?_⟩; intro x
  induction x using (measure T.level).wf.induction with
  | h x ih =>
    by_cases eq : x = T.root
    · subst x; exact Reachable.rfl
    · exact (ih _ (T.lower x eq)).trans (((parentFits T _ _).mpr (.inr ⟨eq,rfl⟩)).reachable)

private theorem eq_parentGraph {T : Rooting n} {G : SimpleGraph (Fin n)} (fit : Fits T G) :
    G = parentGraph T := by ext u v; exact (fit u v).trans (parentFits T u v).symm

private theorem parentTree (T : Rooting n) : (parentGraph T).IsTree := by
  classical
  rw [isTree_iff_connected_and_card]; refine ⟨parentConnected T,?_⟩
  let S : Finset (Fin n) := univ.erase T.root
  let e (x : Fin n) := s(T.parent x, x)
  have edges : (parentGraph T).edgeFinset = S.image e := by
    ext z; induction z using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset,(show s(u, v) ∈ (parentGraph T).edgeSet ↔ _ from parentFits T u v)]
      constructor
      · rintro (⟨nu,h⟩ | ⟨nv,h⟩)
        · exact mem_image.mpr ⟨u,by simpa [S] using nu,by simp [e,h,Sym2.eq_swap]⟩
        · exact mem_image.mpr ⟨v,by simpa [S] using nv,by simp [e,h]⟩
      · intro h; obtain ⟨x,hx,he⟩ := mem_image.mp h
        have ne : x ≠ T.root := (mem_erase.mp hx).1
        rcases Sym2.eq_iff.mp he with ⟨a,b⟩ | ⟨a,b⟩ <;> subst x
        · exact Or.inr ⟨ne,a⟩
        · exact Or.inl ⟨ne,a⟩
  have inj : Set.InjOn e (S : Set (Fin n)) := by
    intro x hx y hy eq
    rcases Sym2.eq_iff.mp eq with ⟨_,h⟩ | ⟨h,k⟩
    · exact h
    · have a := T.lower x (mem_erase.mp hx).1; have b := T.lower y (mem_erase.mp hy).1
      rw [h] at a; rw [← k] at b; omega
  rw [Nat.card_eq_fintype_card,← edgeFinset_card,edges,card_image_of_injOn inj]
  simpa [S] using card_erase_add_one (mem_univ T.root)

private def adjLists (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : DirectedAdjacency (Fin n) :=
  ⟨List.finRange n,List.nodup_finRange _,fun _ => List.mem_finRange _,
    fun x => (List.finRange n).filter fun y => decide (G.Adj x y)⟩

private theorem lists_edge {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {x y : Fin n} :
    (adjLists G).Edge x y ↔ G.Adj x y := by simp [DirectedAdjacency.Edge,adjLists]

private theorem lists_reach {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {x y : Fin n}
    (h : G.Reachable x y) : (adjLists G).Reachable x y := by
  rw [DirectedAdjacency.reachable_iff_reflTransGen]
  exact Relation.ReflTransGen.mono (fun _ _ e => lists_edge.mpr e) _ _
    ((SimpleGraph.reachable_iff_reflTransGen _ _).mp h)

private theorem bfs_tables (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n)
    (hc : G.Connected) :
    let F := (bfsWithParents (adjLists G) r).ret
    ∀ x, x ≠ r → ∃ p d, F.predecessor x = some p ∧ G.Adj p x ∧
      F.distance p = some d ∧ F.distance x = some (d + 1) := by
  intro F x nx
  have yes : F.predecessor x ≠ none := by
    intro no; rcases (predecessor_eq_none_iff (adjLists G) r x).mp no with eq | noPath
    · exact nx eq
    · exact noPath (lists_reach (hc.preconnected r x))
  obtain ⟨p,h⟩ := Option.ne_none_iff_exists'.mp yes
  obtain ⟨d,a,b⟩ := predecessor_distance (adjLists G) r x p h
  exact ⟨p,d,h,lists_edge.mp (predecessor_edge _ _ _ _ h),a,b⟩

/-- **Recognizing and orienting the input tree.** Breadth-first predecessors and levels
supply the parent and level tables. Return them only if every nonroot has a lower-level
parent and the parent edges give precisely the original graph.

Source: the rooted component decomposition in Aminian et al.,
[§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6); the checked BFS adapter is given here. -/
def orient? (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) : Option (Rooting n) :=
  let F := (bfsWithParents (adjLists G) r).ret
  let p := fun x => (F.predecessor x).getD r
  let d := fun x => (F.distance x).getD 0
  if h : ∀ x, x ≠ r → d (p x) < d x then
    let T : Rooting n := ⟨r,p,d,h⟩
    if ∀ u v, G.Adj u v ↔ (u ≠ r ∧ p u = v) ∨ (v ≠ r ∧ p v = u) then some T else none
  else none

/-- **The orientation succeeds exactly on trees.** On success the root is the chosen
originator and the parent edges are the input graph's edges. Failure means the input is
not a tree, not that a general loopy graph cannot broadcast.

Source: the single-neighbor case of Aminian et al.,
[§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6). The recognition criterion is proved here. -/
theorem orient?_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) :
    match orient? G r with
    | some T => T.root = r ∧ Fits T G ∧ G.IsTree
    | none => ¬ G.IsTree := by
  let F := (bfsWithParents (adjLists G) r).ret
  let p := fun x => (F.predecessor x).getD r
  let d := fun x => (F.distance x).getD 0
  have props (tree : G.IsTree) (x) (ne : x ≠ r) : d (p x) < d x ∧ G.Adj (p x) x := by
    obtain ⟨y,b,pr,adj,dy,dx⟩ := bfs_tables G r tree.connected x ne
    change F.predecessor x = _ at pr; change F.distance y = _ at dy; change F.distance x = _ at dx
    simp [p,d,pr,dy,dx,adj]
  by_cases lower : ∀ x, x ≠ r → d (p x) < d x
  · rw [orient?,dite_eq_left lower]
    let T : Rooting n := ⟨r,p,d,lower⟩
    by_cases fit : ∀ u v, G.Adj u v ↔ (u ≠ r ∧ p u = v) ∨ (v ≠ r ∧ p v = u)
    · rw [ite_eq_left fit]
      have h : Fits T G := fit
      exact ⟨rfl,h,eq_parentGraph h ▸ parentTree T⟩
    · rw [ite_eq_right fit]; intro tree; apply fit
      have sub : parentGraph T ≤ G := by
        intro u v e; rcases (parentFits T u v).mp e with ⟨nu,hu⟩ | ⟨nv,hv⟩
        · exact hu ▸ (props tree u nu).2.symm
        · exact hv ▸ (props tree v nv).2
      have eq : G = parentGraph T := le_antisymm
        ((isTree_iff_minimal_connected.mp tree).2 (parentConnected T) sub) sub
      exact eq ▸ parentFits T
  · rw [orient?,dite_eq_right lower]; exact fun tree => lower (fun x nx => (props tree x nx).1)

/-- **Minimum tree telephone broadcast with actual calls.** Given an undirected graph
and a source vertex, return no result for a nontree. On a tree return the least number
of rounds and the unordered edges called in each round, in chronological order.

Source: Aminian et al., [§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6), for the
single-neighbor recurrence; reconstruction and nontree detection are proved here. -/
def treeBroadcast (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) :
    Option (ℕ × List (Finset (Sym2 (Fin n)))) := (orient? G r).map schedule

/-- **Only nontrees are rejected.** For any source the solver returns no result exactly
when the graph is not a tree. A disconnected graph and a connected graph with a cycle
are both outside the tree algorithm's domain.

Source: the single-neighbor component case of Aminian et al.,
[§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6); this domain test is proved here. -/
theorem treeBroadcast_eq_none_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) :
    treeBroadcast G r = none ↔ ¬ G.IsTree := by
  have spec := orient?_spec G r; unfold treeBroadcast
  cases h : orient? G r with
  | none => rw [h] at spec; exact ⟨fun _ => spec,fun _ => rfl⟩
  | some T => rw [h] at spec; exact ⟨nofun,fun no => (no spec.2.2).elim⟩

private instance edgeDec (i : MinimumBroadcastTimeInstance) : DecidableRel (Graph i).Adj :=
  inferInstanceAs (DecidableRel (fromRel
    (fun u v : Fin i.1 => ((u : ℕ),(v : ℕ)) ∈ i.2.1)).Adj)

/-- **Tree broadcast directly from the instance's edge list.** The specified vertex is
the source. The minimum time and schedule depend on the graph and source, not on the
instance's proposed bound.

Source: Aminian et al., [§1, p. 1](https://arxiv.org/pdf/2501.12316v2#page=1), for the
graph and single-source problem. The edge-list adapter is given here. -/
def solveInstance (i : MinimumBroadcastTimeInstance) (r : Fin i.1) :
    Option (ℕ × List (Finset (Sym2 (Fin i.1)))) := treeBroadcast (Graph i) r

/-- **Sharp finishing time for the original undirected broadcast problem.** On a tree
with singleton base, the returned list realizes the time shown, starting at the source
and ending with all vertices informed. Any budget below that time is infeasible, and
every budget at least that large admits a schedule (allowing idle rounds at the end).
A nontree is rejected regardless of its budget.

Source: Aminian et al., [§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6), for ranking
single-neighbor components by remaining time; the equivalence with edge-set steps is proved here. -/
theorem solveInstance_spec (i : MinimumBroadcastTimeInstance)
    (r : Fin i.1) (base : baseSet i = {r}) :
    match solveInstance i r with
    | none => ¬ (Graph i).IsTree
    | some (k,rounds) => (Graph i).IsTree ∧ rounds.length = k ∧
        (∃ V : ℕ → Set (Fin i.1), V 0 = {r} ∧ V k = Set.univ ∧
          ∀ j (hj : j < rounds.length), BroadcastStep i (V j) (rounds[j] : Set _) (V (j + 1))) ∧
        (MinimumBroadcastTimeFeasible i ↔ k ≤ i.2.2.2) := by
  have result := orient?_spec (Graph i) r
  unfold solveInstance treeBroadcast; cases h : orient? (Graph i) r with
  | none => rw [h] at result; exact result
  | some T =>
    rw [h] at result; obtain ⟨root,fit,tree⟩ := result
    obtain ⟨len,initial,doneBy,steps⟩ := schedule_spec T fit
    exact ⟨tree,len,⟨_,initial.trans (by rw [root]),doneBy,steps⟩,
      feasible_iff T fit (base.trans (by rw [root]))⟩

end Cslib.Algorithms.Lean.TreeTelephoneBroadcast
