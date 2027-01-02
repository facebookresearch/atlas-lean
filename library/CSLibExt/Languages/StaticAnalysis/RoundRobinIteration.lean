/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.DepthFirstSearchParenthesis
public import CSLibExt.Languages.StaticAnalysis.MeetOverAllPathsModel
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.WithBot
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.List.Chain
import Mathlib.Order.Hom.WithTopBot
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic.Common

/-!
# Round-robin dataflow iteration in reverse postorder

A flow graph is a finite directed graph with an entry node from which every node is reachable.
Its depth-first search from the entry, which takes the out-neighbours of a node in the order of
the node's adjacency list, gives a depth-first spanning tree and a finishing order. Round-robin
iteration visits the nodes again and again in reverse postorder (latest finished first). Visiting
a node meets its current value with the transferred current values of its predecessors, in place.
The iteration stops after the first pass that changes nothing.

Data flows in the meet convention: values lie in a meet-semilattice with a least element `⊥`,
which is the value at the entry, and the value kept for a node is the one that holds on entry to
it, before the node's own transfer function applies.

## Main definitions

* `FlowGraph`: a finite directed graph with ordered adjacency lists and an entry node from which
  every node is reachable. The order of the adjacency lists fixes the depth-first spanning tree
  and the reverse postorder, so statements about all flow graphs cover the trees of all orders.
* `FlowGraph.IsBackEdge`, `FlowGraph.loopConnectedness`: the edges from a node to one of its
  ancestors in the depth-first spanning tree, and the largest number of them on a cycle-free path.
* `FlowGraph.rounds`, `FlowGraph.passCount`: the values after a number of passes, and the number
  of passes until the iteration stops.
* `FlowGraph.roundsK`, `FlowGraph.passCountK`: Algorithm K, whose nodes other than the entry start
  without a value.
* `FlowGraph.roundsMK`, `FlowGraph.passCountMK`: Algorithm MK, whose nodes other than the entry
  start at a greatest element.
* `pathEntryValues`: the values that paths from the entry carry to the entry point of a node.

## Main results

* `FlowGraph.isBackEdge_iff_finishIndex_le`: an edge is a back edge exactly when its target
  finishes no earlier than its source.
* `FlowGraph.isMeetOverAllPaths_of_passCountK_lt_top`: with transfer functions that preserve binary
  meets, Algorithm K stops only at the meet-over-all-paths solution.
* `FlowGraph.passCountK_lt_top`: on a semilattice without infinite strictly descending chains,
  Algorithm K stops.

## References

* J. B. Kam and J. D. Ullman, "Global Data Flow Analysis and Iterative Algorithms", *Journal of
  the ACM* 23(1) (1976), 158–171, doi:10.1145/321921.321938 (not read; unverified).
-/

@[expose] public section

namespace Cslib.StaticAnalysis

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.DepthFirstSearch
open Cslib.Algorithms.Lean.StronglyConnectedLowlink

universe u

/-- **Flow graph.** A finite directed graph with ordered adjacency lists, together with an entry
node from which every node is reachable. The entry may have predecessors, and self-loops are
allowed. -/
structure FlowGraph (V : Type u) extends DirectedAdjacency V where
  /-- The entry node. -/
  entry : V
  /-- Every node is reachable from the entry. -/
  reachable_entry : ∀ v, toDirectedAdjacency.Reachable entry v

namespace FlowGraph

variable {V : Type u} [DecidableEq V] [Hashable V] (G : FlowGraph V)

/-- **Depth-first traversal of a flow graph.** The depth-first search of the flow graph from its
entry, taking the out-neighbours of each node in the order of its adjacency list. Its recorded
(child, parent) pairs are the arcs of the depth-first spanning tree. -/
def traversal : Traversal V := dfs G.toDirectedAdjacency [G.entry]

/-- **Reverse postorder of a flow graph.** The nodes from the latest finished to the earliest
finished in the depth-first search from the entry. -/
def reversePostorder : List V := decreasingFinish G.toDirectedAdjacency [G.entry]

/-- **Finishing index.** The position of a node in the finishing order of the depth-first search
from the entry. Reverse postorder visits a node with a larger finishing index first. -/
def finishIndex (v : V) : ℕ := G.traversal.postorder.idxOf v

/-- **Back edge.** An edge from `u` to `v` is a back edge of the depth-first spanning tree when
`v` is an ancestor of `u` in that tree. Every node is an ancestor of itself, so self-loops are
back edges. -/
def IsBackEdge (u v : V) : Prop := G.Edge u v ∧ TreeAncestor G.traversal.parents v u

open Classical in
/-- **Number of back edges on a path.** The number of pairs of consecutive entries `u, v` of a
list of nodes for which there is a back edge from `u` to `v`. -/
noncomputable def backEdgeCount : List V → ℕ
  | u :: v :: w => (if G.IsBackEdge u v then 1 else 0) + backEdgeCount (v :: w)
  | _ => 0

/-- **Loop connectedness.** The largest number of back edges on a cycle-free path of the flow
graph: a list of distinct nodes, starting anywhere, with an edge from each entry to the next. -/
noncomputable def loopConnectedness : ℕ :=
  sSup {m | ∃ w : List V, w.IsChain G.Edge ∧ w.Nodup ∧ G.backEdgeCount w = m}

section Iteration

variable {M : Type*} [SemilatticeInf M]

/-- **Visiting a node.** Replace the value at `n` by its meet with the values `φ p (x p)` of all
predecessors `p` of `n`, and keep the values at the other nodes. The meet over no predecessors is
the greatest element of `M`. -/
def visit [OrderTop M] (φ : V → M → M) (x : V → M) (n : V) : V → M :=
  Function.update x n (x n ⊓ (G.transpose.adjacency n).toFinset.inf fun p => φ p (x p))

/-- **One pass.** Visit every node once, in reverse postorder and in place: each visit uses the
values left by the visits before it. -/
def pass [OrderTop M] (φ : V → M → M) (x : V → M) : V → M :=
  G.reversePostorder.foldl (G.visit φ) x

/-- **Values after a number of passes.** Start from the least element at the entry and the
greatest element at every other node, and make `k` passes. -/
def rounds [OrderTop M] [OrderBot M] (φ : V → M → M) (k : ℕ) : V → M :=
  (G.pass φ)^[k] fun n => if n = G.entry then ⊥ else ⊤

/-- **Number of passes.** The number of passes made until the iteration stops, when it stops
after the first pass that changes no value. That last pass is counted. The number is `⊤` if every
pass changes some value. -/
noncomputable def passCount [OrderTop M] [OrderBot M] (φ : V → M → M) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : G.rounds φ (k + 1) = G.rounds φ k), ((k + 1 : ℕ) : ℕ∞)

end Iteration

section Algorithms

variable {L : Type*} [SemilatticeInf L] [OrderBot L]

/-- **Values computed by Algorithm K.** Round-robin iteration in reverse postorder with transfer
function `f v` at node `v`, on a meet-semilattice `L` with least element `⊥` and possibly no
greatest element. The entry starts at `⊥`; every other node starts at the element `⊤` adjoined to
`L`, which stands for a node without a value yet. A predecessor without a value contributes
nothing to a meet, so the first pass computes the first value of each node from the predecessors
visited before it. `G.roundsK f k` holds the values after `k` passes, that first pass included. -/
def roundsK (f : V → L → L) (k : ℕ) : V → WithTop L :=
  G.rounds (fun v => WithTop.map (f v)) k

/-- **Number of passes of Algorithm K.** The number of passes until Algorithm K stops, counting
both the pass that computes the first values and the last pass, which changes nothing; `⊤` if it
does not stop. -/
noncomputable def passCountK (f : V → L → L) : ℕ∞ :=
  G.passCount fun v => WithTop.map (f v)

/-- **Values computed by Algorithm MK.** Round-robin iteration in reverse postorder with transfer
function `f v` at node `v`, on a meet-semilattice `L` with least element `⊥` and greatest element
`⊤`. The entry starts at `⊥` and every other node at `⊤`. `G.roundsMK f k` holds the values after
`k` passes. -/
def roundsMK [OrderTop L] (f : V → L → L) (k : ℕ) : V → L := G.rounds f k

/-- **Number of passes of Algorithm MK.** The number of passes until Algorithm MK stops, counting
the last pass, which changes nothing; `⊤` if it does not stop. -/
noncomputable def passCountMK [OrderTop L] (f : V → L → L) : ℕ∞ := G.passCount f

end Algorithms

/-! ### Back edges and the finishing order -/

private theorem mem_postorder (v : V) : v ∈ G.traversal.postorder :=
  (mem_postorder_iff_reachable _ _ v).2 ⟨G.entry, by simp, G.reachable_entry v⟩

open DepthFirstSearch.Internal in
/-- **Back edges by finishing order.** An edge of a flow graph from `u` to `v` is a back edge of
the depth-first spanning tree if and only if `v` finishes no earlier than `u`. -/
theorem isBackEdge_iff_finishIndex_le {u v : V} (huv : G.Edge u v) :
    G.IsBackEdge u v ↔ G.finishIndex u ≤ G.finishIndex v := by
  have hanc : ∀ a b, TreeAncestor G.traversal.parents a b →
      G.finishIndex b ≤ G.finishIndex a := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | tail _ hbc ih =>
      exact (idxOf_lt_of_before (child_before_parent_postorder _ _ _ _ hbc)
        (postorder_nodup _ _)).le.trans ih
  refine ⟨fun h => hanc v u h.2, fun hle => ⟨huv, ?_⟩⟩
  obtain ⟨final, hsteps, hwork, hfin⟩ := dfs_is_left_first G.toDirectedAdjacency [G.entry]
  obtain ⟨hI, h2⟩ := ParenInternal.inv2_steps _ _ hsteps
  have hfin' : finish final = G.traversal := hfin
  have hpost : ∀ x, x ∈ final.postorderRev := fun x => by
    simpa [← hfin', finish] using G.mem_postorder x
  have hpre : ∀ x, x ∈ final.preorderRev := fun x => h2.postSub x (hpost x)
  have hle' : ParenInternal.postS final u ≤ ParenInternal.postS final v := by
    simpa [finishIndex, ← hfin', finish, ParenInternal.postS] using hle
  rw [← hfin']
  simp only [finish, treeAncestor_reverse]
  have hedge := hI.edge u (hpre u) v huv
  rw [hwork] at hedge
  simp only [List.not_mem_nil, false_or] at hedge
  rcases hedge.2 with hdesc | hlt
  · -- `v` is also a descendant of `u`, so the two finish together.
    have h1 := hanc u v (by rw [← hfin']; simpa [finish, treeAncestor_reverse] using hdesc)
    have huv' : u = v := (List.idxOf_inj (G.mem_postorder u)).1 (le_antisymm hle h1)
    exact huv' ▸ .refl
  · by_contra hn
    exact absurd ((h2.paren v u (hpre v) (hpre u) hlt hn).2 (hpost u)) (by omega)

/-- **Edges that are not back edges.** An edge of a flow graph from `u` to `v` is not a back edge
of the depth-first spanning tree if and only if `v` finishes before `u`, that is, if and only if
reverse postorder visits `u` before `v`. -/
theorem not_isBackEdge_iff_finishIndex_lt {u v : V} (huv : G.Edge u v) :
    ¬ G.IsBackEdge u v ↔ G.finishIndex v < G.finishIndex u := by
  rw [G.isBackEdge_iff_finishIndex_le huv, not_le]

/-! ### Loop connectedness -/

/-- A first step along a back edge adds one to the number of back edges on a path. -/
theorem backEdgeCount_cons_cons_of_isBackEdge {u v : V} (h : G.IsBackEdge u v) (w : List V) :
    G.backEdgeCount (u :: v :: w) = G.backEdgeCount (v :: w) + 1 := by
  rw [backEdgeCount, ite_eq_left h, Nat.add_comm]

/-- A first step that is not along a back edge leaves the number of back edges on a path
unchanged. -/
theorem backEdgeCount_cons_cons_of_not_isBackEdge {u v : V} (h : ¬ G.IsBackEdge u v)
    (w : List V) : G.backEdgeCount (u :: v :: w) = G.backEdgeCount (v :: w) := by
  rw [backEdgeCount, ite_eq_right h, Nat.zero_add]

/-- If a finite set `T` contains the target of every back edge that is not a self-loop, a list of
distinct nodes has at most `T.card` back edges. -/
theorem backEdgeCount_le_card {T : Finset V}
    (hT : ∀ u v, G.IsBackEdge u v → u ≠ v → v ∈ T) {w : List V} (hw : w.Nodup) :
    G.backEdgeCount w ≤ T.card := by
  cases w with
  | nil => simp [backEdgeCount]
  | cons u w =>
    refine le_trans ?_ (Finset.card_le_card (Finset.inter_subset_right (s₁ := w.toFinset)))
    induction w generalizing u with
    | nil => simp [backEdgeCount]
    | cons v w ih =>
      obtain ⟨hu, hvw⟩ := List.nodup_cons.1 hw
      by_cases hb : G.IsBackEdge u v
      · have hv : v ∉ w := (List.nodup_cons.1 hvw).1
        rw [G.backEdgeCount_cons_cons_of_isBackEdge hb, List.toFinset_cons,
          Finset.insert_inter_of_mem (hT u v hb fun h => hu (h ▸ List.mem_cons_self)),
          Finset.card_insert_of_notMem (by simp [hv])]
        exact Nat.succ_le_succ (ih v hvw)
      · rw [G.backEdgeCount_cons_cons_of_not_isBackEdge hb]
        exact (ih v hvw).trans
          (Finset.card_le_card (Finset.inter_subset_inter_right (by simp)))

/-- If a finite set `T` contains the target of every back edge that is not a self-loop, the loop
connectedness is at most `T.card` (`csSup_le` with `backEdgeCount_le_card`). -/
theorem loopConnectedness_le_card {T : Finset V}
    (hT : ∀ u v, G.IsBackEdge u v → u ≠ v → v ∈ T) : G.loopConnectedness ≤ T.card :=
  csSup_le ⟨0, [], by simp [backEdgeCount]⟩ (by
    rintro m ⟨w, -, hnd, rfl⟩
    exact G.backEdgeCount_le_card hT hnd)

/-- A path of distinct nodes has at most as many back edges as the loop connectedness
(`le_csSup`; the numbers of back edges are bounded by the number of nodes). -/
theorem backEdgeCount_le_loopConnectedness {w : List V} (hw : w.IsChain G.Edge)
    (hnd : w.Nodup) : G.backEdgeCount w ≤ G.loopConnectedness := by
  refine le_csSup ⟨G.vertices.toFinset.card, ?_⟩ ⟨w, hw, hnd, rfl⟩
  rintro m ⟨w', -, hnd', rfl⟩
  exact G.backEdgeCount_le_card (fun _ v _ _ => by simpa using G.vertices_complete v) hnd'

/-- The number of back edges on a path that passes through `m` is the sum of the numbers on the
part up to `m` and on the part from `m`. -/
theorem backEdgeCount_append (q : List V) (m : V) (r : List V) :
    G.backEdgeCount (q ++ m :: r) = G.backEdgeCount (q ++ [m]) + G.backEdgeCount (m :: r) := by
  induction q with
  | nil => simp [backEdgeCount]
  | cons u q ih =>
    cases q with
    | nil => simp [backEdgeCount]
    | cons v q => simpa [backEdgeCount, Nat.add_assoc] using ih

/-- Every node is reached from the entry by a path without back edges: the path in the
depth-first spanning tree, listed by `List.exists_isChain_cons_of_relationReflTransGen`. -/
theorem exists_path_backEdgeCount_eq_zero (n : V) : ∃ w : List V,
    (G.entry :: w).IsChain G.Edge ∧ (G.entry :: w).getLast? = some n ∧
      G.backEdgeCount (G.entry :: w) = 0 := by
  have hpre : n ∈ G.traversal.preorder :=
    (mem_preorder_iff_reachable _ _ n).2 ⟨G.entry, by simp, G.reachable_entry n⟩
  obtain ⟨r, hr, hchain⟩ := parent_chain_reaches_root _ _ n hpre
  have hr' : r = G.entry := by simpa using forestRoot_mem_roots _ _ r hr
  subst hr'
  have htree : Relation.ReflTransGen (fun p c => G.Edge p c ∧ ¬ G.IsBackEdge p c) G.entry n := by
    refine Relation.ReflTransGen.mono (fun p c hcp => ?_) _ _ (Relation.reflTransGen_swap.2 hchain)
    have hedge : G.Edge p c := parent_edge _ _ c p hcp
    exact ⟨hedge, (G.not_isBackEdge_iff_finishIndex_lt hedge).2 (idxOf_lt_of_before
      (child_before_parent_postorder _ _ c p hcp) (postorder_nodup _ _))⟩
  obtain ⟨w, hw, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen htree
  refine ⟨w, hw.imp fun _ _ h => h.1, ?_, ?_⟩
  · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast]
  · clear hlast
    generalize G.entry = u at hw
    induction w generalizing u with
    | nil => simp [backEdgeCount]
    | cons v w ih =>
      obtain ⟨huv, hw⟩ := List.isChain_cons_cons.1 hw
      rw [G.backEdgeCount_cons_cons_of_not_isBackEdge huv.2]
      exact ih v hw

/-! ### One pass -/

section Pass

variable {M : Type*} [SemilatticeInf M]

omit [Hashable V] in
private theorem mem_predecessors_iff {p n : V} :
    p ∈ (G.transpose.adjacency n).toFinset ↔ G.Edge p n := by
  rw [List.mem_toFinset]
  exact DirectedAdjacency.edge_transpose

/-- **Values after one pass.** After a pass, the value at `n` is the meet of its old value with the
values transferred along the edges into `n`. A predecessor that finishes later than `n` was
visited before `n` in the pass and contributes its new value; any other contributes its old
value. -/
theorem pass_apply [OrderTop M] (φ : V → M → M) (x : V → M) (n : V) :
    G.pass φ x n = x n ⊓ (G.transpose.adjacency n).toFinset.inf fun p =>
      φ p (if G.finishIndex n < G.finishIndex p then G.pass φ x p else x p) := by
  have hfold : G.pass φ x = G.traversal.postorder.foldr (fun m y => G.visit φ y m) x := by
    simp [pass, reversePostorder, decreasingFinish, traversal, List.foldl_reverse]
  have hnot : ∀ (l : List V) (m : V), m ∉ l →
      l.foldr (fun m y => G.visit φ y m) x m = x m := by
    intro l m hm
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.mem_cons, not_or] at hm
      rw [List.foldr_cons, visit, Function.update_of_ne hm.1, ih hm.2]
  have key : ∀ l : List V, l.Nodup → ∀ m ∈ l,
      l.foldr (fun m y => G.visit φ y m) x m =
        x m ⊓ (G.transpose.adjacency m).toFinset.inf fun p =>
          φ p (if l.idxOf m < l.idxOf p then l.foldr (fun m y => G.visit φ y m) x p
            else x p) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha, hnd⟩ := List.nodup_cons.1 hl
      have hne : ∀ p, p ≠ a → (a :: l).foldr (fun m y => G.visit φ y m) x p =
          l.foldr (fun m y => G.visit φ y m) x p := fun p hp => by
        rw [List.foldr_cons, visit, Function.update_of_ne hp]
      intro m hm
      by_cases hma : m = a
      · subst hma
        have hself : (m :: l).foldr (fun m y => G.visit φ y m) x m =
            x m ⊓ (G.transpose.adjacency m).toFinset.inf fun p =>
              φ p (l.foldr (fun m y => G.visit φ y m) x p) := by
          rw [List.foldr_cons, visit, Function.update_self, hnot l m ha]
        rw [hself]
        congr 1
        refine Finset.inf_congr rfl fun p _ => ?_
        rw [List.idxOf_cons_self]
        by_cases hp : p = m
        · subst hp
          rw [List.idxOf_cons_self, ite_eq_right (lt_irrefl 0), hnot l p ha]
        · rw [List.idxOf_cons_ne _ (Ne.symm hp), ite_eq_left (Nat.succ_pos _)]
          exact congrArg (φ p) (hne p hp).symm
      · have hml : m ∈ l := (List.mem_cons.1 hm).resolve_left hma
        rw [hne m hma, ih hnd m hml]
        congr 1
        refine Finset.inf_congr rfl fun p _ => ?_
        rw [List.idxOf_cons_ne _ (Ne.symm hma)]
        by_cases hp : p = a
        · subst hp
          rw [List.idxOf_cons_self, ite_eq_right (Nat.not_lt_zero _),
            ite_eq_left (by rw [List.idxOf_eq_length ha]; exact List.idxOf_lt_length_of_mem hml),
            hnot l p ha]
        · rw [List.idxOf_cons_ne _ (Ne.symm hp), hne p hp]
          simp only [Nat.succ_lt_succ_iff]
  rw [hfold]
  exact key _ (postorder_nodup _ _) n (G.mem_postorder n)

/-- A pass does not increase any value. -/
theorem pass_le [OrderTop M] (φ : V → M → M) (x : V → M) : G.pass φ x ≤ x := fun n => by
  rw [G.pass_apply]
  exact inf_le_left

/-- After a pass, the value at `n` is at most the transferred new value of a predecessor `p` if the
edge from `p` to `n` is not a back edge. -/
theorem pass_le_of_not_isBackEdge [OrderTop M] (φ : V → M → M) (x : V → M) {p n : V}
    (hpn : G.Edge p n) (hb : ¬ G.IsBackEdge p n) : G.pass φ x n ≤ φ p (G.pass φ x p) := by
  rw [G.pass_apply φ x n]
  refine inf_le_right.trans ((Finset.inf_le (G.mem_predecessors_iff.2 hpn)).trans_eq ?_)
  rw [ite_eq_left ((G.not_isBackEdge_iff_finishIndex_lt hpn).1 hb)]

/-- After a pass, the value at `n` is at most the transferred old value of each predecessor, when
the transfer functions are monotone. -/
theorem pass_le_of_edge [OrderTop M] {φ : V → M → M} (hφ : ∀ v, Monotone (φ v)) (x : V → M)
    {p n : V} (hpn : G.Edge p n) : G.pass φ x n ≤ φ p (x p) := by
  rw [G.pass_apply φ x n]
  refine inf_le_right.trans ((Finset.inf_le (G.mem_predecessors_iff.2 hpn)).trans (hφ p ?_))
  split
  · exact G.pass_le φ x p
  · exact le_rfl

/-- **Lower bounds after a pass.** Suppose `y` is at most the old values and, for every edge from
`p` to `n`, the value `y n` is at most the transfer of `y p` if the edge is not a back edge, and
at most the transfer of the old value at `p` if it is. If the transfer functions are monotone, `y`
is at most the values after the pass. -/
theorem le_pass [OrderTop M] {φ : V → M → M} (hφ : ∀ v, Monotone (φ v)) {x y : V → M}
    (hyx : y ≤ x) (hnb : ∀ p n, G.Edge p n → ¬ G.IsBackEdge p n → y n ≤ φ p (y p))
    (hb : ∀ p n, G.IsBackEdge p n → y n ≤ φ p (x p)) : y ≤ G.pass φ x := by
  suffices ∀ j n, G.traversal.postorder.length - G.finishIndex n ≤ j → y n ≤ G.pass φ x n from
    fun n => this _ n le_rfl
  intro j
  induction j with
  | zero =>
    intro n hn
    have : G.finishIndex n < G.traversal.postorder.length :=
      List.idxOf_lt_length_of_mem (G.mem_postorder n)
    omega
  | succ j ih =>
    intro n hn
    rw [G.pass_apply]
    refine le_inf (hyx n) (Finset.le_inf fun p hp => ?_)
    have hpn := G.mem_predecessors_iff.1 hp
    split
    · next hlt =>
      refine (hnb p n hpn ((G.not_isBackEdge_iff_finishIndex_lt hpn).2 hlt)).trans (hφ p ?_)
      exact ih p (by omega)
    · next hlt =>
      exact hb p n ((G.isBackEdge_iff_finishIndex_le hpn).2 (not_lt.1 hlt))

/-! ### Values along paths -/

/-- **Transfer along a path.** The composite of the transfer functions of the nodes of a list, in
order, without the last node: the effect of the path on data from the entry point of its first
node to the entry point of its last node. -/
def pathTransfer {M : Type*} (φ : V → M → M) (w : List V) (a : M) : M :=
  w.dropLast.foldl (fun a v => φ v a) a

omit [DecidableEq V] [Hashable V] in
/-- The transfer along a path starts with the transfer at its first node, unless this is also its
last node. -/
theorem pathTransfer_cons_cons {M : Type*} (φ : V → M → M) (u v : V) (w : List V) (a : M) :
    pathTransfer φ (u :: v :: w) a = pathTransfer φ (v :: w) (φ u a) := rfl

omit [DecidableEq V] [Hashable V] in
/-- The transfer along a path through `m` is the transfer along the part up to `m` followed by the
transfer along the part from `m` (`List.foldl_append`). -/
theorem pathTransfer_append {M : Type*} (φ : V → M → M) (q : List V) (m : V) (r : List V)
    (a : M) :
    pathTransfer φ (q ++ m :: r) a = pathTransfer φ (m :: r) (pathTransfer φ (q ++ [m]) a) := by
  rw [pathTransfer, List.dropLast_append_cons, List.foldl_append, pathTransfer, pathTransfer,
    List.dropLast_concat]

omit [DecidableEq V] [Hashable V] in
/-- If every transfer function preserves binary meets, so does the transfer along a path
(`List.foldl_hom₂`). -/
theorem pathTransfer_inf {φ : V → M → M} (hφ : ∀ v a b, φ v (a ⊓ b) = φ v a ⊓ φ v b)
    (w : List V) (a b : M) :
    pathTransfer φ w (a ⊓ b) = pathTransfer φ w a ⊓ pathTransfer φ w b :=
  List.foldl_hom₂ _ _ _ _ _ a b fun a b v => (hφ v a b).symm

omit [DecidableEq V] [Hashable V] in
/-- If every transfer function is monotone, so is the transfer along a path
(`List.foldl_monotone`). -/
theorem monotone_pathTransfer {φ : V → M → M} (hφ : ∀ v, Monotone (φ v)) (w : List V) :
    Monotone (pathTransfer φ w) :=
  List.foldl_monotone hφ _

omit [DecidableEq V] [Hashable V] in
private theorem pathTransfer_top [OrderTop M] {φ : V → M → M} (hφ : ∀ v, φ v ⊤ = ⊤)
    (w : List V) : pathTransfer φ w ⊤ = ⊤ :=
  List.foldl_fixed' hφ _

/-! ### Several passes -/

variable [OrderTop M] [OrderBot M]

/-- One more pass is made on the values left by the first `k` passes
(`Function.iterate_succ_apply'`). -/
theorem rounds_succ (φ : V → M → M) (k : ℕ) :
    G.rounds φ (k + 1) = G.pass φ (G.rounds φ k) :=
  Function.iterate_succ_apply' _ _ _

/-- Further passes do not increase any value: the iterates of a function below the identity
decrease (`Function.antitone_iterate_of_le_id`). -/
theorem antitone_rounds (φ : V → M → M) : Antitone (G.rounds φ) := fun _ _ h =>
  Function.antitone_iterate_of_le_id (G.pass_le φ) h _

/-- The value at the entry stays at the least element. -/
theorem rounds_entry (φ : V → M → M) (k : ℕ) : G.rounds φ k G.entry = ⊥ :=
  le_bot_iff.1 ((G.antitone_rounds φ (Nat.zero_le k) G.entry).trans (by simp [rounds]))

/-- Once a pass changes nothing, no later pass changes anything: the values are then a fixed point
of the pass (`Function.iterate_fixed`). -/
theorem rounds_eq_of_succ_eq {φ : V → M → M} {k : ℕ}
    (hk : G.rounds φ (k + 1) = G.rounds φ k) {j : ℕ} (hj : k ≤ j) :
    G.rounds φ j = G.rounds φ k := by
  rw [rounds_succ] at hk
  rw [← Nat.sub_add_cancel hj, rounds, Function.iterate_add_apply]
  exact Function.iterate_fixed hk (j - k)

/-- The iteration stops within `k` passes if and only if one of the passes `1, …, k` changes
nothing. This unfolds the infimum in `passCount` (`iInf_lt_iff`), since a bound by `k` is a strict
bound by `k + 1` (`ENat.lt_natCast_add_one_iff`). -/
theorem passCount_le_iff {φ : V → M → M} {k : ℕ} :
    G.passCount φ ≤ k ↔ ∃ j < k, G.rounds φ (j + 1) = G.rounds φ j := by
  simp only [passCount, ← ENat.lt_natCast_add_one_iff, iInf_lt_iff, exists_prop]
  exact exists_congr fun j => by rw [and_comm]; norm_cast; rw [Nat.add_lt_add_iff_right]

/-- Once the iteration has stopped, the values do not change any more. -/
theorem rounds_eq_of_passCount_le {φ : V → M → M} {k j : ℕ} (hk : G.passCount φ ≤ k)
    (hj : k ≤ j) : G.rounds φ j = G.rounds φ k := by
  obtain ⟨i, hik, hi⟩ := G.passCount_le_iff.1 hk
  exact (G.rounds_eq_of_succ_eq hi (by omega)).trans (G.rounds_eq_of_succ_eq hi hik.le).symm

/-- If pass `k + 1` changes some value, the iteration makes at least `k + 2` passes (`le_iInf₂`
with `rounds_eq_of_succ_eq`). -/
theorem le_passCount_of_rounds_succ_ne {φ : V → M → M} {k : ℕ}
    (hk : G.rounds φ (k + 1) ≠ G.rounds φ k) : ((k + 2 : ℕ) : ℕ∞) ≤ G.passCount φ :=
  le_iInf₂ fun j hj => Nat.cast_le.2 <| by
    by_contra! hlt
    exact hk ((G.rounds_eq_of_succ_eq hj (by omega)).trans
      (G.rounds_eq_of_succ_eq hj (by omega)).symm)

/-- **Information crosses one back edge per pass.** Let the transfer functions be monotone and
let `k ≥ 1`. If a path from `u` to `n` has `b` back edges, the value at `n` after `k + b` passes is
at most the transfer along the path of the value at `u` after `k` passes. -/
theorem rounds_le_pathTransfer {φ : V → M → M} (hφ : ∀ v, Monotone (φ v)) {w : List V} {u n : V}
    {k : ℕ} (hk : 1 ≤ k) (hw : (u :: w).IsChain G.Edge) (hn : (u :: w).getLast? = some n) :
    G.rounds φ (k + G.backEdgeCount (u :: w)) n ≤ pathTransfer φ (u :: w) (G.rounds φ k u) := by
  induction w generalizing u k with
  | nil =>
    obtain rfl : u = n := by simpa using hn
    exact le_rfl
  | cons v w ih =>
    rw [List.isChain_cons_cons] at hw
    rw [List.getLast?_cons_cons] at hn
    rw [pathTransfer_cons_cons]
    by_cases hb : G.IsBackEdge u v
    · rw [G.backEdgeCount_cons_cons_of_isBackEdge hb, ← Nat.add_assoc, Nat.add_right_comm]
      refine (ih (Nat.le_add_left 1 k) hw.2 hn).trans (monotone_pathTransfer hφ _ ?_)
      rw [rounds_succ]
      exact G.pass_le_of_edge hφ _ hw.1
    · rw [G.backEdgeCount_cons_cons_of_not_isBackEdge hb]
      refine (ih hk hw.2 hn).trans (monotone_pathTransfer hφ _ ?_)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [rounds_succ]
      exact G.pass_le_of_not_isBackEdge φ _ hw.1 hb

/-- **Lower bounds by path values.** Let the transfer functions and a further function `ψ` preserve
binary meets and the greatest element. After any number of passes, `ψ` of the value at `n` is at
least every lower bound of the values that `ψ` takes at the transfers of `⊥` along the paths from
the entry to `n`. -/
theorem le_apply_rounds {φ : V → M → M} (hinf : ∀ v a b, φ v (a ⊓ b) = φ v a ⊓ φ v b)
    (htop : ∀ v, φ v ⊤ = ⊤) {ψ : M → M} (hψinf : ∀ a b, ψ (a ⊓ b) = ψ a ⊓ ψ b) (hψtop : ψ ⊤ = ⊤)
    {n : V} {c : M}
    (hc : ∀ w, (G.entry :: w).IsChain G.Edge → (G.entry :: w).getLast? = some n →
      c ≤ ψ (pathTransfer φ (G.entry :: w) ⊥)) (k : ℕ) : c ≤ ψ (G.rounds φ k n) := by
  -- `ψ` of the value at a node `u`, transferred along any path from `u` to `n`, stays above `c`.
  suffices ∀ k u w, (u :: w).IsChain G.Edge → (u :: w).getLast? = some n →
      c ≤ ψ (pathTransfer φ (u :: w) (G.rounds φ k u)) from
    this k n [] (List.isChain_singleton n) rfl
  intro k
  induction k with
  | zero =>
    intro u w hw hn
    by_cases hu : u = G.entry
    · subst hu
      rw [rounds_entry]
      exact hc w hw hn
    · have : G.rounds φ 0 u = ⊤ := by simp [rounds, hu]
      rw [this, pathTransfer_top htop, hψtop]
      exact le_top
  | succ k ih =>
    suffices ∀ j u w, G.traversal.postorder.length - G.finishIndex u ≤ j →
        (u :: w).IsChain G.Edge → (u :: w).getLast? = some n →
        c ≤ ψ (pathTransfer φ (u :: w) (G.rounds φ (k + 1) u)) from
      fun u w => this _ u w le_rfl
    intro j
    induction j with
    | zero =>
      intro u w hu
      have : G.finishIndex u < G.traversal.postorder.length :=
        List.idxOf_lt_length_of_mem (G.mem_postorder u)
      omega
    | succ j ihj =>
      intro u w hu hw hn
      rw [rounds_succ, pass_apply, pathTransfer_inf hinf, hψinf,
        Finset.apply_inf_eq_inf_comp (fun a => ψ (pathTransfer φ (u :: w) a))
          (fun a b => by rw [pathTransfer_inf hinf, hψinf]) (by rw [pathTransfer_top htop, hψtop])]
      refine le_inf (ih u w hw hn) (Finset.le_inf fun p hp => ?_)
      have hpu := G.mem_predecessors_iff.1 hp
      have hw' : (p :: u :: w).IsChain G.Edge := List.isChain_cons_cons.2 ⟨hpu, hw⟩
      have hn' : (p :: u :: w).getLast? = some n := by rwa [List.getLast?_cons_cons]
      change c ≤ ψ (pathTransfer φ (p :: u :: w) _)
      split
      · rw [← rounds_succ]
        exact ihj p _ (by omega) hw' hn'
      · exact ih p _ hw' hn'

end Pass

end FlowGraph

/-! ### Path values at entry points -/

section PathEntryValues

variable {N L : Type*}

/-- **Value along a path, before the last node.** For a sequence of nodes `ss` and length `k`,
apply the transfers at `ss 0, …, ss (k - 1)` in that order to the initial value `ι`. The zero-edge
path has value `ι`. The transfer at the last node `ss k` is not applied, unlike in `pathValue`. -/
def pathEntryValue (f : N → L → L) (ι : L) (ss : ℕ → N) : ℕ → L
  | 0 => ι
  | k + 1 => pathValue f ι ss k

/-- **Values over all paths, at the entry point of a node.** The set of values that the finite
runs from `s` to `n` carry to the entry point of `n`: the transfers of all nodes of the run
except its last node are applied to `ι`. Paths may revisit nodes. -/
def pathEntryValues (g : LTS N Unit) (s : N) (f : N → L → L) (ι : L) (n : N) : Set L :=
  {v | ∃ (ss : ℕ → N) (k : ℕ), ss 0 = s ∧ ss k = n ∧ g.FiniteRun ss k ∧
    pathEntryValue f ι ss k = v}

/-- The value along a path is the transfer at its last node of the value before that node. -/
theorem pathValue_eq_apply_pathEntryValue (f : N → L → L) (ι : L) (ss : ℕ → N) (k : ℕ) :
    pathValue f ι ss k = f (ss k) (pathEntryValue f ι ss k) := by
  cases k <;> rfl

/-- The path values at `n` are the images under the transfer at `n` of the path values at the
entry point of `n`. -/
theorem pathValues_eq_image (g : LTS N Unit) (s : N) (f : N → L → L) (ι : L) (n : N) :
    pathValues g s f ι n = f n '' pathEntryValues g s f ι n := by
  ext v
  constructor
  · rintro ⟨ss, k, hs, rfl, hr, rfl⟩
    exact ⟨_, ⟨ss, k, hs, rfl, hr, rfl⟩, (pathValue_eq_apply_pathEntryValue f ι ss k).symm⟩
  · rintro ⟨_, ⟨ss, k, hs, rfl, hr, rfl⟩, rfl⟩
    exact ⟨ss, k, hs, rfl, hr, pathValue_eq_apply_pathEntryValue f ι ss k⟩

end PathEntryValues

namespace FlowGraph

section AlgorithmK

variable {V : Type u} {L : Type*}

private theorem exists_path_of_finiteRun (G : FlowGraph V) (f : V → L → L) (ι : L)
    {ss : ℕ → V} {k : ℕ} (hr : G.toLTS.FiniteRun ss k) :
    ∃ w, (ss 0 :: w).IsChain G.Edge ∧ (ss 0 :: w).getLast? = some (ss k) ∧
      pathTransfer f (ss 0 :: w) ι = pathEntryValue f ι ss k := by
  induction k with
  | zero => exact ⟨[], by simp, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨w, hw, hlast, hval⟩ := ih (LTS.finiteRun_mono hr k.le_succ)
    obtain ⟨⟨⟩, he⟩ := hr k k.lt_succ_self
    obtain ⟨q, hq⟩ := List.getLast?_eq_some_iff.1 hlast
    refine ⟨w ++ [ss (k + 1)], ?_, List.getLast?_concat (l := _ :: w), ?_⟩
    · rw [← List.cons_append, hq, List.append_assoc]
      rw [hq] at hw
      exact List.isChain_append_cons_cons.2 ⟨hw, he, by simp⟩
    · rw [← List.cons_append, hq, List.append_assoc, List.singleton_append, pathTransfer_append,
        ← hq, hval]
      exact (pathValue_eq_apply_pathEntryValue f ι ss k).symm

private theorem exists_finiteRun_of_path (G : FlowGraph V) (f : V → L → L) (ι : L)
    {u n : V} {w : List V} (hw : (u :: w).IsChain G.Edge) (hn : (u :: w).getLast? = some n) :
    ∃ (ss : ℕ → V) (k : ℕ), ss 0 = u ∧ ss k = n ∧ G.toLTS.FiniteRun ss k ∧
      pathEntryValue f ι ss k = pathTransfer f (u :: w) ι := by
  induction w generalizing u ι with
  | nil => exact ⟨fun _ => u, 0, rfl, by simpa using hn, LTS.finiteRun_zero, rfl⟩
  | cons v w ih =>
    rw [List.isChain_cons_cons] at hw
    rw [List.getLast?_cons_cons] at hn
    obtain ⟨ss, k, h0, hk, hr, hval⟩ := ih (f u ι) hw.2 hn
    have hshift : ∀ j, pathValue f ι (fun i => Nat.casesOn i u ss) j =
        pathEntryValue f (f u ι) ss j := by
      intro j
      induction j with
      | zero => rfl
      | succ j ihj =>
        change f (ss j) (pathValue f ι _ j) = pathValue f (f u ι) ss j
        rw [ihj, pathValue_eq_apply_pathEntryValue]
    refine ⟨fun i => Nat.casesOn i u ss, k + 1, rfl, hk, ?_, (hshift k).trans hval⟩
    intro i hi
    cases i with
    | zero => exact ⟨(), by simpa [DirectedAdjacency.toLTS, h0] using hw.1⟩
    | succ i => exact hr i (by omega)

/-- **Meet-over-all-paths solution.** `G.IsMeetOverAllPaths f a` says that, for every node `n`, the
value `a n` is the greatest lower bound of the values that the paths from the entry carry to the
entry point of `n`, starting from `⊥`, and that `f n (a n)` is the greatest lower bound of the
values of these paths after the transfer at `n`. The second clause is the meet-over-all-paths
solution whose paths apply the transfers of all their nodes (`pathValues`). -/
def IsMeetOverAllPaths [SemilatticeInf L] [OrderBot L] (G : FlowGraph V) (f : V → L → L)
    (a : V → L) : Prop :=
  ∀ n, IsGLB (pathEntryValues G.toLTS G.entry f ⊥ n) (a n) ∧
    IsGLB (pathValues G.toLTS G.entry f ⊥ n) (f n (a n))

/-- **Path values at entry points as transfers along lists.** In a flow graph, the values that
paths, starting with `ι`, carry from the entry to the entry point of `n` are the transfers of `ι`
along the lists of nodes that start at the entry, end at `n` and have an edge from each node to
the next. -/
theorem mem_pathEntryValues_iff (G : FlowGraph V) (f : V → L → L) (ι : L) (n : V) (v : L) :
    v ∈ pathEntryValues G.toLTS G.entry f ι n ↔ ∃ w, (G.entry :: w).IsChain G.Edge ∧
      (G.entry :: w).getLast? = some n ∧ pathTransfer f (G.entry :: w) ι = v := by
  constructor
  · rintro ⟨ss, k, hs, rfl, hr, rfl⟩
    rw [← hs]
    exact G.exists_path_of_finiteRun f ι hr
  · rintro ⟨w, hw, hn, rfl⟩
    exact G.exists_finiteRun_of_path f ι hw hn

private theorem pathTransfer_map_coe (f : V → L → L) (w : List V) (a : L) :
    pathTransfer (fun v => WithTop.map (f v)) w (a : WithTop L) = (pathTransfer f w a : L) :=
  List.foldl_hom (fun a : L => (a : WithTop L)) fun _ _ => rfl

variable [SemilatticeInf L]

private theorem withTop_map_inf {f : L → L} (hf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (a b : WithTop L) : WithTop.map f (a ⊓ b) = WithTop.map f a ⊓ WithTop.map f b :=
  map_inf (InfHom.withTop ⟨f, hf⟩) a b

variable [DecidableEq V] [Hashable V] (G : FlowGraph V) [OrderBot L]

/-- After a pass of Algorithm K, the value at `n` is at most the transferred old value of each
predecessor, when the transfer functions are monotone. -/
theorem roundsK_succ_le_of_edge {f : V → L → L} (hf : ∀ v, Monotone (f v)) {p n : V}
    (hpn : G.Edge p n) (k : ℕ) :
    G.roundsK f (k + 1) n ≤ WithTop.map (f p) (G.roundsK f k p) := by
  rw [roundsK, rounds_succ]
  exact G.pass_le_of_edge (fun v => (hf v).withTop_map) _ hpn

/-- After a pass of Algorithm K, the value at `n` is at most the transferred new value of a
predecessor `p` if the edge from `p` to `n` is not a back edge. -/
theorem roundsK_succ_le_of_not_isBackEdge (f : V → L → L) {p n : V} (hpn : G.Edge p n)
    (hb : ¬ G.IsBackEdge p n) (k : ℕ) :
    G.roundsK f (k + 1) n ≤ WithTop.map (f p) (G.roundsK f (k + 1) p) := by
  rw [roundsK, rounds_succ]
  exact G.pass_le_of_not_isBackEdge _ _ hpn hb

/-- **Lower bounds after a pass of Algorithm K.** Let the transfer functions be monotone. If `y` is
at most the old values, and for every edge from `p` to `n` the value `y n` is at most the transfer
of `y p` if the edge is not a back edge and of the old value at `p` if it is, then `y` is at most
the values after the pass. -/
theorem le_roundsK_succ {f : V → L → L} (hf : ∀ v, Monotone (f v)) {y : V → WithTop L} {k : ℕ}
    (hy : y ≤ G.roundsK f k)
    (hnb : ∀ p n, G.Edge p n → ¬ G.IsBackEdge p n → y n ≤ WithTop.map (f p) (y p))
    (hb : ∀ p n, G.IsBackEdge p n → y n ≤ WithTop.map (f p) (G.roundsK f k p)) :
    y ≤ G.roundsK f (k + 1) := by
  rw [roundsK, rounds_succ]
  exact G.le_pass (fun v => (hf v).withTop_map) hy hnb hb

/-- **Algorithm K and back edges.** Let the transfer functions preserve binary meets. If a path
from the entry to `n` has `b` back edges, then after `b + 1` or more passes the value of Algorithm
K at `n` is at most the value that the path carries to the entry point of `n`. -/
theorem roundsK_le_pathTransfer {f : V → L → L} (hf : ∀ v a b, f v (a ⊓ b) = f v a ⊓ f v b)
    {w : List V} {n : V} {k : ℕ} (hw : (G.entry :: w).IsChain G.Edge)
    (hn : (G.entry :: w).getLast? = some n) (hk : G.backEdgeCount (G.entry :: w) < k) :
    G.roundsK f k n ≤ (pathTransfer f (G.entry :: w) ⊥ : L) := by
  have h := G.rounds_le_pathTransfer
    (fun v => Monotone.of_map_inf (withTop_map_inf (hf v))) le_rfl hw hn
  rw [rounds_entry, ← WithTop.coe_bot, pathTransfer_map_coe] at h
  exact (G.antitone_rounds _ (by omega) n).trans h

/-- Let the transfer functions preserve binary meets. If the values of Algorithm K after `k` passes
are at most the values that all paths carry from the entry, they form the meet-over-all-paths
solution, and later passes change nothing. -/
theorem isMeetOverAllPaths_of_roundsK_le {f : V → L → L}
    (hf : ∀ v a b, f v (a ⊓ b) = f v a ⊓ f v b) {k : ℕ}
    (hle : ∀ n w, (G.entry :: w).IsChain G.Edge → (G.entry :: w).getLast? = some n →
      G.roundsK f k n ≤ (pathTransfer f (G.entry :: w) ⊥ : L)) :
    ∃ a : V → L, (∀ j, k ≤ j → ∀ n, G.roundsK f j n = a n) ∧ G.IsMeetOverAllPaths f a := by
  have hlower : ∀ (g : L → L) (_ : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (n : V) (c : WithTop L),
      (∀ w, (G.entry :: w).IsChain G.Edge → (G.entry :: w).getLast? = some n →
        c ≤ (g (pathTransfer f (G.entry :: w) ⊥) : L)) →
      ∀ j, c ≤ WithTop.map g (G.roundsK f j n) := by
    intro g hg n c hc j
    refine G.le_apply_rounds (fun v => withTop_map_inf (hf v)) (fun v => WithTop.map_top _)
      (withTop_map_inf hg) (WithTop.map_top _) ?_ j
    intro w hw hn
    rw [← WithTop.coe_bot, pathTransfer_map_coe]
    exact hc w hw hn
  have hne : ∀ n, G.roundsK f k n ≠ ⊤ := fun n => by
    obtain ⟨w, hw, hn, -⟩ := G.exists_path_backEdgeCount_eq_zero n
    exact ((hle n w hw hn).trans_lt (WithTop.coe_lt_top _)).ne
  choose a ha using fun n => WithTop.ne_top_iff_exists.1 (hne n)
  have hle' : ∀ n v, v ∈ pathEntryValues G.toLTS G.entry f ⊥ n → a n ≤ v := by
    intro n v hv
    obtain ⟨w, hw, hn, rfl⟩ := (G.mem_pathEntryValues_iff f ⊥ n v).1 hv
    exact WithTop.coe_le_coe.1 ((ha n).trans_le (hle n w hw hn))
  refine ⟨a, fun j hj n => ?_, fun n => ⟨⟨fun v => hle' n v, fun c hc => ?_⟩, ?_, fun c hc => ?_⟩⟩
  · rw [ha]
    refine le_antisymm (G.antitone_rounds _ hj n) ?_
    simpa using hlower id (fun _ _ => rfl) n _ (hle n) j
  · have h := hlower id (fun _ _ => rfl) n c (fun w hw hn => WithTop.coe_le_coe.2
      (hc ((G.mem_pathEntryValues_iff f ⊥ n _).2 ⟨w, hw, hn, rfl⟩))) k
    rw [← ha n] at h
    exact WithTop.coe_le_coe.1 h
  · rw [pathValues_eq_image]
    rintro _ ⟨v, hv, rfl⟩
    exact Monotone.of_map_inf (hf n) (hle' n v hv)
  · rw [pathValues_eq_image] at hc
    have h := hlower (f n) (hf n) n c (fun w hw hn => WithTop.coe_le_coe.2
      (hc ⟨_, (G.mem_pathEntryValues_iff f ⊥ n _).2 ⟨w, hw, hn, rfl⟩, rfl⟩)) k
    rw [← ha n] at h
    exact WithTop.coe_le_coe.1 h

/-- **Algorithm K stops only at the meet-over-all-paths solution.** Let the transfer functions
preserve binary meets. If Algorithm K stops, then every node has a value in `L` from the last pass
on, later passes keep these values, and they form the meet-over-all-paths solution with the least
element at the entry.

Source: J. B. Kam and J. D. Ullman, "Global Data Flow Analysis and Iterative Algorithms", *Journal
of the ACM* 23(1) (1976), 158–171, doi:10.1145/321921.321938, Theorem 1
(not read; unverified). -/
theorem isMeetOverAllPaths_of_passCountK_lt_top {f : V → L → L}
    (hf : ∀ v a b, f v (a ⊓ b) = f v a ⊓ f v b) (hstop : G.passCountK f < ⊤) :
    ∃ a : V → L, (∀ k : ℕ, G.passCountK f ≤ k → ∀ n, G.roundsK f k n = a n) ∧
      G.IsMeetOverAllPaths f a := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hstop.ne
  obtain ⟨a, ha, hmop⟩ := G.isMeetOverAllPaths_of_roundsK_le hf (k := m) fun n w hw hn => by
    have hstable : G.roundsK f (m + G.backEdgeCount (G.entry :: w) + 1) = G.roundsK f m :=
      G.rounds_eq_of_passCount_le hm.symm.le (by omega)
    rw [← hstable]
    exact G.roundsK_le_pathTransfer hf hw hn (by omega)
  refine ⟨a, fun k hk => ha k (Nat.cast_le.1 (hm.le.trans hk)), hmop⟩

/-- **Algorithm K stops under the descending chain condition.** If `L` has no infinite strictly
descending chain, as when the chains descending from each element have bounded length, Algorithm K
stops after finitely many passes, for all transfer functions
(`WellFoundedGT.monotone_chain_condition` for the order dual). -/
theorem passCountK_lt_top [WellFoundedLT L] (f : V → L → L) : G.passCountK f < ⊤ := by
  let _ : Fintype V :=
    ⟨G.vertices.toFinset, fun v => List.mem_toFinset.2 (G.vertices_complete v)⟩
  obtain ⟨k, hk⟩ := WellFoundedGT.monotone_chain_condition
    (α := (V → WithTop L)ᵒᵈ) ⟨fun k => OrderDual.toDual (G.roundsK f k), G.antitone_rounds _⟩
  have hle : G.passCountK f ≤ ((k + 1 : ℕ) : ℕ∞) :=
    G.passCount_le_iff.2 ⟨k, Nat.lt_succ_self k, (hk (k + 1) k.le_succ).symm⟩
  exact hle.trans_lt (ENat.natCast_lt_top _)

end AlgorithmK

end FlowGraph

end Cslib.StaticAnalysis
