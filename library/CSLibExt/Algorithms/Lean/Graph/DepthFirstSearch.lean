/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency

import Mathlib.Data.Finset.Card
import Std.Data.HashSet.Lemmas

/-!
# Depth-first search on ordered directed-adjacency graphs

This module implements left-first depth-first search with discovery order,
finish order, and discovering-parent edges. The executable uses a linearly
threaded `Std.HashSet` for visited vertices and reverse-list accumulators.
With expected constant-time lawful hashing and adjacency lists whose total
length is `E`, traversal takes expected `O(R + V + E)` time for `R` scheduled
roots and `V` discovered vertices.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DepthFirstSearch

universe u

set_option warn.classDefReducibility false in
attribute [local instance 5] instDecidableEqOfLawfulBEq

/-- **Depth-first traversal record.** A traversal over a vertex type $V$ consists of three lists: a
preorder (discovery order) list of vertices, a postorder (finish order) list of vertices, and a
list of parent pairs in $V \times V$, each stored as $(\text{child}, \text{parent})$.

No condition relating the three lists is imposed by the record itself. -/
structure Traversal (V : Type u) where
  preorder : List V
  postorder : List V
  parents : List (V × V)
deriving Repr, DecidableEq

namespace Internal

inductive Frame (V : Type u) where
  | enter (parent : Option V) (vertex : V)
  | exit (vertex : V)
deriving DecidableEq

structure Machine (V : Type u) [BEq V] [Hashable V] where
  work : List (Frame V)
  visited : Std.HashSet V
  preorderRev : List V
  postorderRev : List V
  parentsRev : List (V × V)

def enterFrames {V : Type u} (parent : Option V) (xs : List V) : List (Frame V) :=
  xs.map (Frame.enter parent)

def initial {V : Type u} [BEq V] [Hashable V] [LawfulBEq V] (roots : List V) : Machine V where
  work := enterFrames none roots
  visited := ∅
  preorderRev := []
  postorderRev := []
  parentsRev := []

def finish {V : Type u} [BEq V] [Hashable V] (s : Machine V) : Traversal V where
  preorder := s.preorderRev.reverse
  postorder := s.postorderRev.reverse
  parents := s.parentsRev.reverse

def loop {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (s : Machine V) : Machine V :=
  match _hwork : s.work with
  | [] => s
  | Frame.exit v :: work =>
      loop adj roots { s with work := work, postorderRev := v :: s.postorderRev }
  | Frame.enter parent v :: work =>
      if _hv : v ∈ s.visited then
        loop adj roots { s with work := work }
      else
        let parentsRev :=
          match parent with
          | none => s.parentsRev
          | some u => (v, u) :: s.parentsRev
        loop adj roots {
          work := enterFrames (some v) (adj.adjacency v) ++ Frame.exit v :: work
          visited := s.visited.insert v
          preorderRev := v :: s.preorderRev
          postorderRev := s.postorderRev
          parentsRev := parentsRev
        }
termination_by (adj.vertices.length - s.visited.size, s.work.length)
decreasing_by
  · apply Prod.Lex.right
    simp [_hwork]
  · apply Prod.Lex.right
    simp [_hwork]
  · apply Prod.Lex.left
    rw [Std.HashSet.size_insert]
    simp only [_hv, ↓reduceIte]
    have hnodup : s.visited.toList.Nodup := by
      apply List.nodup_iff_pairwise_ne.mpr
      simpa only [beq_eq_false_iff_ne] using s.visited.distinct_toList
    have hproper : s.visited.toList.toFinset ⊂ adj.vertices.toFinset :=
      Finset.ssubset_iff_subset_ne.mpr ⟨by
        intro vertex _
        exact List.mem_toFinset.mpr (adj.vertices_complete vertex), by
        intro h
        apply _hv
        have : v ∈ adj.vertices.toFinset :=
          List.mem_toFinset.mpr (adj.vertices_complete v)
        have : v ∈ s.visited.toList.toFinset := by rwa [h]
        exact Std.HashSet.mem_toList.mp (List.mem_toFinset.mp this)⟩
    have hcard : s.visited.size < adj.vertices.length := by
      rw [← Std.HashSet.length_toList,
        ← List.toFinset_card_of_nodup hnodup,
        ← List.toFinset_card_of_nodup adj.vertices_nodup]
      exact Finset.card_lt_card hproper
    omega

end Internal

open Internal

/-- **Left-first depth-first search.** Given a directed graph $G$ with ordered adjacency lists
and an ordered list of roots, depth-first search processes the roots from left to right,
skipping roots already visited. Visiting an unvisited vertex $v$ marks it visited and records its
discovery, then processes the out-neighbours of $v$ in adjacency-list order, visiting each one
not yet visited at that moment and recording $v$ as its parent, and finally records that $v$ has
finished. The result is the traversal consisting of the vertices in discovery order (preorder),
the vertices in finish order (postorder), and the (child, parent) pairs in the order the children
were discovered. -/
def dfs {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) : Traversal V :=
  finish (loop adj roots (initial roots))

namespace Internal

inductive Step {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) :
    Machine V → Machine V → Prop where
  | skip (s : Machine V) (parent : Option V) (v : V) (work : List (Frame V))
      (hw : s.work = Frame.enter parent v :: work) (hv : v ∈ s.visited) :
      Step adj roots s { s with work := work }
  | discover (s : Machine V) (parent : Option V) (v : V) (work : List (Frame V))
      (hw : s.work = Frame.enter parent v :: work) (hv : v ∉ s.visited) :
      Step adj roots s {
        work := enterFrames (some v) (adj.adjacency v) ++ Frame.exit v :: work
        visited := s.visited.insert v
        preorderRev := v :: s.preorderRev
        postorderRev := s.postorderRev
        parentsRev :=
          match parent with
          | none => s.parentsRev
          | some u => (v, u) :: s.parentsRev
      }
  | exit (s : Machine V) (v : V) (work : List (Frame V))
      (hw : s.work = Frame.exit v :: work) :
      Step adj roots s { s with work := work, postorderRev := v :: s.postorderRev }

/-- Zero or more independent DFS machine steps. -/
abbrev Steps {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) :=
  Relation.ReflTransGen (Step adj roots)

end Internal

/-- **Occurring before in a list.** For elements $x$ and $y$ and a list $xs$, $x$ occurs before
$y$ in $xs$ when there are lists $a$, $b$ and $c$ such that $xs$ is the concatenation of $a$, the
element $x$, $b$, the element $y$ and $c$; that is, some occurrence of $x$ lies at a strictly
earlier position than some occurrence of $y$. -/
def Before {V : Type u} (x y : V) (xs : List V) : Prop :=
  ∃ a b c, xs = a ++ x :: b ++ y :: c

/-- **Parent relation of a list of pairs.** Given a list $P$ of (child, parent) pairs, $p$ is a
parent of $c$ in $P$ when the pair $(c, p)$ occurs in $P$. -/
def ParentRel {V : Type u} (parents : List (V × V)) (child parent : V) : Prop :=
  (child, parent) ∈ parents

/-- The vertices of the `exit` frames of a work list, in work-list order. -/
private def exitVertices {V : Type u} : List (Frame V) → List V
  | [] => []
  | Frame.enter _ _ :: work => exitVertices work
  | Frame.exit v :: work => v :: exitVertices work

private theorem exitVertices_push {V : Type u} (parent : Option V) (xs : List V)
    (work : List (Frame V)) : exitVertices (enterFrames parent xs ++ work) = exitVertices work := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

/-- In a valid work list, every `enter` frame with no parent holds a scheduled root, and every
`enter` frame for `v` with parent `u` comes from an edge from `u` to `v` and is followed, somewhere
later in the list, by an `exit` frame for `u`. -/
private def WorkValid {V : Type u} (adj : DirectedAdjacency V) (roots : List V) :
    List (Frame V) → Prop
  | [] => True
  | Frame.enter none v :: work => v ∈ roots ∧ WorkValid adj roots work
  | Frame.enter (some u) v :: work =>
      (adj.Edge u v ∧ u ∈ exitVertices work) ∧ WorkValid adj roots work
  | Frame.exit _ :: work => WorkValid adj roots work

private theorem WorkValid.initial {V : Type u} {adj : DirectedAdjacency V} {roots xs : List V}
    (h : ∀ x ∈ xs, x ∈ roots) : WorkValid adj roots (enterFrames none xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.forall_mem_cons.mp h
      exact ⟨hx, ih hxs⟩

private theorem WorkValid.push {V : Type u} {adj : DirectedAdjacency V} {roots xs : List V} {v : V}
    {work : List (Frame V)} (hw : WorkValid adj roots work) (h : ∀ x ∈ xs, adj.Edge v x) :
    WorkValid adj roots (enterFrames (some v) xs ++ Frame.exit v :: work) := by
  induction xs with
  | nil => exact hw
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.forall_mem_cons.mp h
      refine ⟨⟨hx, ?_⟩, ih hxs⟩
      change v ∈ exitVertices (enterFrames (some v) xs ++ Frame.exit v :: work)
      rw [exitVertices_push]
      exact List.mem_cons_self

private theorem before_iff {V : Type u} {x y : V} {xs : List V} :
    Before x y xs ↔ [x, y].Sublist xs := by
  constructor
  · rintro ⟨a, b, c, rfl⟩
    exact List.cons_sublist_iff.mpr ⟨a ++ [x], b ++ y :: c, by simp, by simp, by simp⟩
  · intro h
    obtain ⟨_, _, rfl, hx, hy⟩ := List.cons_sublist_iff.mp h
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
    obtain ⟨c, d, rfl⟩ := List.append_of_mem (List.singleton_sublist.mp hy)
    exact ⟨a, b ++ c, d, by simp⟩

private theorem before_reverse {V : Type u} {x y : V} {xs : List V}
    (h : Before x y xs) : Before y x xs.reverse :=
  before_iff.mpr (before_iff.mp h).reverse

section Invariant

variable {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]

/-- The recorded postorder followed by the vertices of the `exit` frames of the work list, in
work-list order. -/
private def finishOrder (s : Machine V) : List V :=
  s.postorderRev.reverse ++ exitVertices s.work

/-- A vertex is pending when it is in the recorded preorder or has an `enter` frame in the work
list. -/
private def Pending (s : Machine V) (v : V) : Prop :=
  v ∈ s.preorderRev ∨ ∃ parent, Frame.enter parent v ∈ s.work

/-- The invariant of the search. The visited set holds exactly the vertices of the recorded
preorder, which has no repeated vertex and is a permutation of `finishOrder`. The work list is
valid. Every scheduled root and every out-neighbour of a discovered vertex is pending. Every
recorded (child, parent) pair is an edge from the parent to the child, with the child before the
parent in the reversed preorder and in `finishOrder`; no vertex is recorded twice as a child; and
zero or more recorded pairs lead from every discovered vertex to a scheduled root. -/
private structure Inv (adj : DirectedAdjacency V) (roots : List V) (s : Machine V) : Prop where
  visited : ∀ v, v ∈ s.visited ↔ v ∈ s.preorderRev
  preorder : s.preorderRev.Nodup
  finish : (finishOrder s).Perm s.preorderRev
  work : WorkValid adj roots s.work
  roots_pending : ∀ r ∈ roots, Pending s r
  edges_pending : ∀ u ∈ s.preorderRev, ∀ v, adj.Edge u v → Pending s v
  parents : ∀ child parent, (child, parent) ∈ s.parentsRev →
    adj.Edge parent child ∧ Before child parent s.preorderRev ∧
      Before child parent (finishOrder s)
  children : (s.parentsRev.map Prod.fst).Nodup
  chains : ∀ v ∈ s.preorderRev, ∃ r ∈ roots, Relation.ReflTransGen (ParentRel s.parentsRev) v r

private theorem inv_initial (adj : DirectedAdjacency V) (roots : List V) :
    Inv adj roots (initial roots) := by
  have none_exit : finishOrder (initial roots) = [] := by
    simpa [exitVertices, finishOrder, initial] using exitVertices_push none roots []
  refine ⟨by simp [initial], by simp [initial], none_exit ▸ .nil, WorkValid.initial fun _ h => h,
    ?_, ?_, ?_, ?_, ?_⟩ <;> simp [initial, Pending, enterFrames]

private theorem Pending.step {adj : DirectedAdjacency V} {roots : List V} {a b : Machine V}
    (hab : Step adj roots a b) (visited : ∀ v, v ∈ a.visited ↔ v ∈ a.preorderRev) {v : V}
    (h : Pending a v) : Pending b v := by
  rcases h with h | ⟨p, h⟩
  · cases hab with
    | discover => exact Or.inl (List.mem_cons_of_mem _ h)
    | skip | exit => exact Or.inl h
  · cases hab with
    | skip parent w work hw hv =>
        rw [hw, List.mem_cons] at h
        rcases h with h | h
        · cases h
          exact Or.inl ((visited v).mp hv)
        · exact Or.inr ⟨p, h⟩
    | discover parent w work hw hv =>
        rw [hw, List.mem_cons] at h
        rcases h with h | h
        · cases h
          exact Or.inl List.mem_cons_self
        · exact Or.inr ⟨p, by simp [h]⟩
    | exit w work hw => exact Or.inr ⟨p, by simpa [hw] using h⟩

private theorem Inv.step {adj : DirectedAdjacency V} {roots : List V} {a b : Machine V}
    (hab : Step adj roots a b) (ha : Inv adj roots a) : Inv adj roots b := by
  obtain ⟨visited, preorder, finish, work, roots_pending, edges_pending, parents, children,
    chains⟩ := ha
  have roots_pending := fun r hr => (roots_pending r hr).step hab visited
  have edges_pending := fun u hu v e => (edges_pending u hu v e).step hab visited
  cases hab with
  | skip parent v rest hw hv =>
      have same : finishOrder { a with work := rest } = finishOrder a := by
        simp [finishOrder, hw, exitVertices]
      refine ⟨visited, preorder, same ▸ finish, ?_, roots_pending, edges_pending, same ▸ parents,
        children, chains⟩
      rw [hw] at work
      cases parent <;> exact work.2
  | exit v rest hw =>
      have same : finishOrder { a with work := rest, postorderRev := v :: a.postorderRev } =
          finishOrder a := by
        simp [finishOrder, hw, exitVertices]
      refine ⟨visited, preorder, same ▸ finish, ?_, roots_pending, edges_pending, same ▸ parents,
        children, chains⟩
      rw [hw] at work
      exact work
  | discover parent v rest hw hv =>
      rw [visited] at hv
      rw [hw] at work
      have order : finishOrder a = a.postorderRev.reverse ++ exitVertices rest := by
        simp [finishOrder, hw, exitVertices]
      rw [order] at finish parents
      have order' (parentsRev : List (V × V)) : finishOrder (V := V) ⟨
          enterFrames (some v) (adj.adjacency v) ++ Frame.exit v :: rest, a.visited.insert v,
          v :: a.preorderRev, a.postorderRev, parentsRev⟩ =
          a.postorderRev.reverse ++ v :: exitVertices rest := by
        simp [finishOrder, exitVertices_push, exitVertices]
      have old {child p : V} (h : (child, p) ∈ a.parentsRev) :
          adj.Edge p child ∧ Before child p (v :: a.preorderRev) ∧
            Before child p (a.postorderRev.reverse ++ v :: exitVertices rest) :=
        ⟨(parents child p h).1, before_iff.mpr ((before_iff.mp (parents child p h).2.1).cons v),
          before_iff.mpr ((before_iff.mp (parents child p h).2.2).trans
            ((List.sublist_cons_self v _).append_left _))⟩
      refine ⟨fun x => ?_, List.nodup_cons.mpr ⟨hv, preorder⟩, ?_, ?_, roots_pending, ?_, ?_, ?_,
        ?_⟩
      · simp [visited, eq_comm (a := x)]
      · rw [order']
        exact List.perm_middle.trans (finish.cons v)
      · refine WorkValid.push ?_ fun x hx => hx
        cases parent <;> exact work.2
      · intro u hu x hux
        rcases List.mem_cons.mp hu with rfl | hu
        · exact Or.inr ⟨some u, by simp [enterFrames, show x ∈ adj.adjacency u from hux]⟩
        · exact edges_pending u hu x hux
      · rw [order']
        cases parent with
        | none => exact fun child p => old
        | some u =>
            intro child p h
            rcases List.mem_cons.mp h with h | h
            · cases h
              have hu : u ∈ a.preorderRev :=
                finish.subset (List.mem_append_right _ work.1.2)
              refine ⟨work.1.1, before_iff.mpr (.cons_cons v (List.singleton_sublist.mpr hu)), ?_⟩
              obtain ⟨x, y, h⟩ := List.append_of_mem work.1.2
              exact ⟨a.postorderRev.reverse, x, y, by simp [h]⟩
            · exact old h
      · cases parent with
        | none => exact children
        | some u =>
            refine List.nodup_cons.mpr ⟨fun h => hv ?_, children⟩
            obtain ⟨⟨child, p⟩, h, eq⟩ := List.mem_map.mp h
            obtain ⟨x, y, z, before⟩ := (parents child p h).2.1
            obtain rfl : child = v := eq
            simp [before]
      · cases parent with
        | none =>
            exact List.forall_mem_cons.mpr ⟨⟨v, work.1, .refl⟩, chains⟩
        | some u =>
            have lift {x r : V} (h : Relation.ReflTransGen (ParentRel a.parentsRev) x r) :
                Relation.ReflTransGen (ParentRel ((v, u) :: a.parentsRev)) x r :=
              Relation.ReflTransGen.mono (fun _ _ => List.mem_cons_of_mem _) _ _ h
            refine List.forall_mem_cons.mpr ⟨?_, fun x hx => ?_⟩
            · obtain ⟨r, hr, h⟩ := chains u (finish.subset (List.mem_append_right _ work.1.2))
              exact ⟨r, hr, .head List.mem_cons_self (lift h)⟩
            · obtain ⟨r, hr, h⟩ := chains x hx
              exact ⟨r, hr, lift h⟩

private theorem loop_steps (adj : DirectedAdjacency V) (roots : List V) (s : Machine V) :
    Steps adj roots s (loop adj roots s) ∧ (loop adj roots s).work = [] := by
  fun_induction loop adj roots s
  case case1 s hw => exact ⟨.refl, hw⟩
  case case2 s v work hw ih => exact ⟨.head (.exit s v work hw) ih.1, ih.2⟩
  case case3 s parent v work hw hv ih => exact ⟨.head (.skip s parent v work hw hv) ih.1, ih.2⟩
  case case4 s parent v work hw hv parents ih =>
    exact ⟨.head (.discover s parent v work hw hv) ih.1, ih.2⟩

private theorem final_inv (adj : DirectedAdjacency V) (roots : List V) :
    Inv adj roots (loop adj roots (initial roots)) := by
  suffices ∀ s, Steps adj roots (initial roots) s → Inv adj roots s from
    this _ (loop_steps adj roots (initial roots)).1
  intro s steps
  induction steps with
  | refl => exact inv_initial adj roots
  | tail _ step ih => exact ih.step step

private theorem dfs_finishOrder (adj : DirectedAdjacency V) (roots : List V) :
    (dfs adj roots).postorder = finishOrder (loop adj roots (initial roots)) := by
  simp [dfs, finish, finishOrder, (loop_steps adj roots (initial roots)).2, exitVertices]

private theorem loop_eq_of_step (adj : DirectedAdjacency V) (roots : List V) (a b : Machine V)
    (hab : Step adj roots a b) : loop adj roots a = loop adj roots b := by
  obtain ⟨work, visited, preorderRev, postorderRev, parentsRev⟩ := a
  cases hab with
  | skip parent v work hw hv =>
      cases hw
      rw [loop]
      simp [show v ∈ visited from hv]
  | discover parent v work hw hv =>
      cases hw
      rw [loop]
      cases parent <;> simp [show v ∉ visited from hv]
  | exit v work hw =>
      cases hw
      rw [loop]

private theorem loop_eq_of_steps (adj : DirectedAdjacency V) (roots : List V) (a b : Machine V)
    (hab : Steps adj roots a b) : loop adj roots a = loop adj roots b := by
  induction hab with
  | refl => rfl
  | tail h step ih => exact ih.trans (loop_eq_of_step adj roots _ _ step)

end Invariant

/-- **Left-first depth-first traversals.** Let $G$ be a finite directed graph given by ordered
adjacency lists and let $r = (r_1, \dots, r_k)$ be a list of root vertices. A traversal $T$ is a
left-first DFS of $G$ from $r$ when some finite run of the following machine ends with an empty
work list and with recorded preorder, postorder and (child, parent) list equal to those of $T$.

The machine holds a work list of frames, each either "enter $v$ with parent $p$" (where the parent
$p$ may be absent) or "exit $v$", a set of visited vertices, and the three recorded lists. It starts
with the frames "enter $r_1$ with no parent", ..., "enter $r_k$ with no parent", no visited vertex
and empty recorded lists. A step removes the first frame of the work list. For "exit $v$" it
appends $v$ to the postorder. For "enter $v$ with parent $p$" it does nothing more if $v$ is
visited; otherwise it marks $v$ visited, appends $v$ to the preorder, appends $(v, p)$ to the
(child, parent) list if $p$ is present, and puts in front of the remaining work the frames
"enter $w$ with parent $v$" for the entries $w$ of the adjacency list of $v$, in order, followed by
"exit $v$". -/
def IsLeftFirstDFS {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (traversal : Traversal V) : Prop :=
  ∃ final, Steps adj roots (initial roots) final ∧ final.work = [] ∧
    finish final = traversal

/-- **Executable DFS meets the left-first specification.** For every directed graph $G$ with
ordered adjacency lists and every ordered list of roots, the traversal computed by left-first
depth-first search of $G$ from these roots conforms to left-first DFS for $G$ and these roots. -/
theorem dfs_is_left_first {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) :
    IsLeftFirstDFS adj roots (dfs adj roots) := by
  exact ⟨loop adj roots (initial roots), (loop_steps adj roots (initial roots)).1,
    (loop_steps adj roots (initial roots)).2, rfl⟩

/-- **The left-first DFS specification determines the traversal.** Let $G$ be a directed graph
with ordered adjacency lists, fix an ordered list of roots, and let $T$ be a traversal. If $T$
conforms to left-first DFS for $G$ and these roots, then $T$ equals the traversal computed by
left-first depth-first search of $G$ from these roots. -/
theorem IsLeftFirstDFS.eq_dfs {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    {adj : DirectedAdjacency V} {roots : List V} {traversal : Traversal V}
    (h : IsLeftFirstDFS adj roots traversal) : traversal = dfs adj roots := by
  rcases h with ⟨final, hsteps, hwork, hfinish⟩
  have hloop := loop_eq_of_steps adj roots _ _ hsteps
  have hterminal : loop adj roots final = final := by
    cases final with
    | mk work visited preorderRev postorderRev parentsRev =>
        simp only at hwork
        subst work
        rw [loop.eq_1]
  rw [hterminal] at hloop
  rw [← hfinish, dfs, hloop]

/-- **Depth-first search discovers only reachable vertices.** Let $G$ be a finite directed graph
given by ordered adjacency lists and let $R$ be a list of roots. Every vertex in the preorder
(discovery order) of the depth-first search of $G$ from $R$ is reachable in $G$ from some root
in $R$ by a directed path (possibly of length zero). -/
theorem preorder_sound {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (v : V)
    (hv : v ∈ (dfs adj roots).preorder) :
    ∃ root ∈ roots, adj.Reachable root v := by
  obtain ⟨root, hroot, chain⟩ := (final_inv adj roots).chains v (by simpa [dfs, finish] using hv)
  refine ⟨root, hroot, ?_⟩
  clear hv
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head step _ ih => exact ih.tail ((final_inv adj roots).parents _ _ step).1

/-- **Depth-first search discovers every reachable vertex.** Let $G$ be a finite directed graph
given by ordered adjacency lists and let $R$ be a list of roots. If a vertex $v$ is reachable in
$G$ from some root in $R$ by a directed path (possibly of length zero), then $v$ occurs in the
preorder (discovery order) of the depth-first search of $G$ from $R$. -/
theorem preorder_complete {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (v : V)
    (hv : ∃ root ∈ roots, adj.Reachable root v) :
    v ∈ (dfs adj roots).preorder := by
  obtain ⟨root, hroot, reachable⟩ := hv
  have seen {x : V} (h : Pending (loop adj roots (initial roots)) x) :
      x ∈ (loop adj roots (initial roots)).preorderRev := by
    simpa [Pending, (loop_steps adj roots (initial roots)).2] using h
  suffices v ∈ (loop adj roots (initial roots)).preorderRev by simpa [dfs, finish] using this
  induction reachable with
  | refl => exact seen ((final_inv adj roots).roots_pending root hroot)
  | tail _ edge ih => exact seen ((final_inv adj roots).edges_pending _ ih _ edge)

/-- **Depth-first search discovers exactly the reachable vertices.** Let $G$ be a finite directed
graph and $R$ a list of root vertices. A vertex $v$ occurs in the discovery order (preorder) of
the depth-first search of $G$ from $R$ if and only if there is a root $r$ in $R$ from which $v$
is reachable in $G$ by a directed path of length zero or more. -/
theorem mem_preorder_iff_reachable {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (v : V) :
    v ∈ (dfs adj roots).preorder ↔
      ∃ root ∈ roots, adj.Reachable root v :=
  ⟨preorder_sound adj roots v, preorder_complete adj roots v⟩

/-- **Depth-first search discovers each vertex at most once.** For every finite directed graph $G$
given by ordered adjacency lists and every list $R$ of roots, the preorder (discovery order) of
the depth-first search of $G$ from $R$ contains no vertex twice. -/
theorem preorder_nodup {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) : (dfs adj roots).preorder.Nodup := by
  simpa [dfs, finish] using (final_inv adj roots).preorder

/-- **Depth-first search finishes exactly the reachable vertices.** Let $G$ be a finite directed
graph and $R$ a list of root vertices. A vertex $v$ occurs in the finish order (postorder) of the
depth-first search of $G$ from $R$ if and only if there is a root $r$ in $R$ from which $v$ is
reachable in $G$ by a directed path of length zero or more. -/
theorem mem_postorder_iff_reachable {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (v : V) :
    v ∈ (dfs adj roots).postorder ↔
      ∃ root ∈ roots, adj.Reachable root v := by
  rw [← mem_preorder_iff_reachable adj roots v, dfs_finishOrder,
    (final_inv adj roots).finish.mem_iff]
  simp [dfs, finish]

/-- **DFS finishes each vertex at most once.** Let $G$ be a finite directed graph and $R$ a list of
root vertices. The finish order (postorder) of the depth-first search of $G$ from $R$ contains no
vertex twice. -/
theorem postorder_nodup {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) : (dfs adj roots).postorder.Nodup := by
  rw [dfs_finishOrder]
  exact (final_inv adj roots).finish.nodup_iff.mpr (final_inv adj roots).preorder

/-- **Roots of a DFS forest.** The forest roots of a traversal $T$ are the vertices of the preorder
of $T$ that do not occur as the child in any (child, parent) pair recorded by $T$, listed in the
order in which they occur in the preorder. -/
def Traversal.forestRoots {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (traversal : Traversal V) : List V :=
  let parented : Std.HashSet V := Std.HashSet.ofList (traversal.parents.map Prod.fst)
  traversal.preorder.filter fun vertex => vertex ∉ parented

/-- **DFS forest roots are distinct.** For every finite directed graph $G$ given by ordered
adjacency lists and every list $r$ of root vertices, the list of forest roots of the left-first
depth-first search of $G$ from $r$ contains no vertex twice. -/
theorem forestRoots_nodup {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) :
    (dfs adj roots).forestRoots.Nodup := by
  exact (preorder_nodup adj roots).filter _

/-- **A DFS forest root has no parent.** Let $G$ be a finite directed graph given by ordered
adjacency lists, let $r$ be a list of root vertices, and let $v$ and $p$ be vertices. If $v$ is a
forest root of the left-first depth-first search of $G$ from $r$, then $(v, p)$ is not among the
(child, parent) pairs recorded by that search. -/
theorem forestRoot_has_no_parent {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (root parent : V)
    (hroot : root ∈ (dfs adj roots).forestRoots) :
    (root, parent) ∉ (dfs adj roots).parents := by
  have hroot' : root ∈ (dfs adj roots).preorder ∧
      ∀ candidate, (root, candidate) ∉ (dfs adj roots).parents := by
    simpa [Traversal.forestRoots] using hroot
  intro hparent
  exact hroot'.2 parent hparent

/-- **DFS parent pairs are graph edges.** Let $G$ be a finite directed graph and $R$ a list of root
vertices, and run depth-first search on $G$ from $R$. If the pair $(c, p)$ occurs in the list of
(child, parent) pairs recorded by the search, then $G$ has a directed edge from $p$ to $c$. -/
theorem parent_edge {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (child parent : V)
    (h : (child, parent) ∈ (dfs adj roots).parents) : adj.Edge parent child :=
  ((final_inv adj roots).parents child parent (by simpa [dfs, finish] using h)).1

/-- **No vertex is recorded twice as a DFS child.** Let $G$ be a finite directed graph and $R$ a
list of root vertices, and run depth-first search on $G$ from $R$. In the list of
(child, parent) pairs recorded by the search, no vertex occurs as the child of more than one
entry; that is, the list of children has no repeated entries. -/
theorem parent_children_nodup {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) :
    ((dfs adj roots).parents.map Prod.fst).Nodup := by
  simpa [dfs, finish] using (final_inv adj roots).children

/-- **Every discovered vertex is a forest root or has a unique parent.** Let $G$ be a finite
directed graph given by ordered adjacency lists, let $r$ be a list of root vertices, and let $v$
be a vertex in the preorder of the left-first depth-first search of $G$ from $r$. Then $v$ is a
forest root of that search, or there is exactly one vertex $p$ such that $(v, p)$ is among the
(child, parent) pairs recorded by the search. -/
theorem mem_forestRoots_or_existsUnique_parent {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (v : V)
    (hv : v ∈ (dfs adj roots).preorder) :
    v ∈ (dfs adj roots).forestRoots ∨
      ∃! parent, (v, parent) ∈ (dfs adj roots).parents := by
  by_cases hchild : v ∈ (dfs adj roots).parents.map Prod.fst
  · right
    simp only [List.mem_map, Prod.exists] at hchild
    rcases hchild with ⟨child, parent, hp, hchild⟩
    subst child
    refine ⟨parent, hp, ?_⟩
    intro other hother
    have hparentsNodup := (parent_children_nodup adj roots).of_map Prod.fst
    have hinj := (List.nodup_map_iff_inj_on hparentsNodup).mp
      (parent_children_nodup adj roots)
    have heq := hinj (v, other) hother (v, parent) hp rfl
    exact congrArg Prod.snd heq
  · left
    simp [Traversal.forestRoots, hv, hchild]

/-- **In preorder, a DFS parent precedes its child.** Let $G$ be a finite directed graph and $R$ a
list of root vertices, and run depth-first search on $G$ from $R$. If the pair $(c, p)$ occurs in
the list of (child, parent) pairs recorded by the search, then $p$ occurs strictly before $c$ in
the discovery order (preorder) of the search. -/
theorem parent_before_child {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (child parent : V)
    (h : (child, parent) ∈ (dfs adj roots).parents) :
    Before parent child (dfs adj roots).preorder := by
  have := ((final_inv adj roots).parents child parent (by simpa [dfs, finish] using h)).2.1
  simpa [dfs, finish] using before_reverse this

/-- **A DFS child finishes before its parent.** Let the vertices be hashable, with a Boolean
equality test that agrees with equality. Let $G$ be a directed graph with ordered adjacency lists
and fix an ordered list of roots. If $(c, p)$ is one of the (child, parent) pairs recorded by the
left-first depth-first search of $G$ from these roots, then $c$ occurs before $p$ in the postorder
(finish order) of that search. -/
theorem child_before_parent_postorder {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (child parent : V)
    (h : (child, parent) ∈ (dfs adj roots).parents) :
    Before child parent (dfs adj roots).postorder := by
  rw [dfs_finishOrder]
  exact ((final_inv adj roots).parents child parent (by simpa [dfs, finish] using h)).2.2

/-- **Decreasing finish order.** For a directed graph $G$ with ordered adjacency lists and an
ordered list of roots, the decreasing finish order is the reverse of the postorder of the
left-first depth-first search of $G$ from those roots: the vertices that search visits, listed
from the latest finished to the earliest finished. -/
def decreasingFinish {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) : List V :=
  (dfs adj roots).postorder.reverse

/-- **In decreasing finish order, a DFS parent precedes its child.** Let $G$ be a finite directed
graph and $R$ a list of root vertices, and run depth-first search on $G$ from $R$. If the pair
$(c, p)$ occurs in the list of (child, parent) pairs recorded by the search, then $p$ occurs
strictly before $c$ in the decreasing finish order, the reverse of the finish order. -/
theorem parent_before_child_decreasingFinish {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (child parent : V)
    (h : (child, parent) ∈ (dfs adj roots).parents) :
    Before parent child (decreasingFinish adj roots) := by
  exact before_reverse (child_before_parent_postorder adj roots child parent h)

/-- **Decreasing finish order lists exactly the vertices reachable from the roots.** Let $G$ be a
finite directed graph given by ordered adjacency lists, let $r$ be a list of root vertices, and let
$v$ be a vertex. Then $v$ occurs in the decreasing finish order of the left-first depth-first
search of $G$ from $r$ if and only if $v$ is reachable in $G$ from some vertex of $r$. -/
theorem mem_decreasingFinish_iff_reachable {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (v : V) :
    v ∈ decreasingFinish adj roots ↔
      ∃ root ∈ roots, adj.Reachable root v := by
  simpa [decreasingFinish] using mem_postorder_iff_reachable adj roots v

/-- **Decreasing finish order has no repeated vertices.** For every directed graph $G$ with
ordered adjacency lists and every ordered list of roots, the decreasing finish order of the
depth-first search of $G$ from those roots contains no vertex twice. -/
theorem decreasingFinish_nodup {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) :
    (decreasingFinish adj roots).Nodup := by
  simpa [decreasingFinish] using postorder_nodup adj roots

private theorem idxOf_lt_of_before {V : Type u} [BEq V] [LawfulBEq V]
    {x y : V} {xs : List V} (hn : xs.Nodup) (h : Before x y xs) :
    xs.idxOf x < xs.idxOf y := by
  rcases h with ⟨a, b, c, rfl⟩
  rw [List.append_assoc] at hn
  rcases List.nodup_append.mp hn with ⟨ha, htail, hdisjA⟩
  rcases List.nodup_cons.mp htail with ⟨hxNotRest, hrest⟩
  rcases List.nodup_append.mp hrest with ⟨hb, hyc, hdisjB⟩
  rcases List.nodup_cons.mp hyc with ⟨hyNotC, hc⟩
  have hxNotA : x ∉ a := by
    intro hx
    exact hdisjA x hx x (by simp) rfl
  have hyNotA : y ∉ a := by
    intro hy
    exact hdisjA y hy y (by simp) rfl
  have hyNotB : y ∉ b := by
    intro hy
    exact hdisjB y hy y (by simp) rfl
  have hxy : x ≠ y := by
    intro hxy
    subst y
    exact hxNotRest (by simp)
  simp [List.idxOf_append, hxNotA, hyNotA, hyNotB, hxy]

private theorem parent_chain_reaches_forestRoot_aux {V : Type u}
    [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (n : Nat) :
    ∀ v, v ∈ (dfs adj roots).preorder →
      (dfs adj roots).preorder.idxOf v ≤ n →
      ∃ r ∈ (dfs adj roots).forestRoots,
        Relation.ReflTransGen (ParentRel (dfs adj roots).parents) v r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro v hv hidx
      rcases mem_forestRoots_or_existsUnique_parent adj roots v hv with hroot | hparent
      · exact ⟨v, hroot, .refl⟩
      · rcases hparent with ⟨parent, hvp, _⟩
        have hbefore := parent_before_child adj roots v parent hvp
        have hparentMem : parent ∈ (dfs adj roots).preorder := by
          rcases hbefore with ⟨a, b, c, heq⟩
          rw [heq]
          simp
        have hlt := idxOf_lt_of_before (preorder_nodup adj roots) hbefore
        rcases ih _ (Nat.lt_of_lt_of_le hlt hidx) parent hparentMem
            (Nat.le_refl _) with ⟨r, hr, hchain⟩
        exact ⟨r, hr, Relation.ReflTransGen.head hvp hchain⟩

/-- **Parent chains in a DFS forest end at a forest root.** Let $G$ be a finite directed graph and
$R$ a list of root vertices, and run depth-first search on $G$ from $R$. Say that $p$ is a recorded
parent of $c$ when the pair $(c, p)$ occurs in the list of (child, parent) pairs recorded by the
search, and call a discovered vertex with no recorded parent a forest root. Then for every
vertex $v$ in the discovery order (preorder) there are $k \ge 0$ and vertices
$v = v_0, v_1, \dots, v_k$ such that each $v_{i+1}$ is a recorded parent of $v_i$ and $v_k$ is a
forest root. -/
theorem parent_chain_reaches_root {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (v : V)
    (hv : v ∈ (dfs adj roots).preorder) :
    ∃ r ∈ (dfs adj roots).forestRoots,
      Relation.ReflTransGen (ParentRel (dfs adj roots).parents) v r := by
  exact parent_chain_reaches_forestRoot_aux adj roots
    ((dfs adj roots).preorder.idxOf v) v hv (Nat.le_refl _)

private theorem transGen_rank_decreases {V : Type u} (rel : V → V → Prop) (rank : V → Nat)
    (hstep : ∀ a b, rel a b → rank b < rank a) (a b : V)
    (h : Relation.TransGen rel a b) : rank b < rank a := by
  induction h with
  | single h => exact hstep _ _ h
  | tail h₁ h₂ ih => exact Nat.lt_trans (hstep _ _ h₂) ih

/-- **The DFS parent relation is acyclic.** Let $G$ be a finite directed graph and $R$ a list of
root vertices, and run depth-first search on $G$ from $R$. Say that $p$ is a recorded parent of $c$
when the pair $(c, p)$ occurs in the list of (child, parent) pairs recorded by the search. Then
there are no $k \ge 1$ and vertices $v_0, v_1, \dots, v_k$ with $v_k = v_0$ such that each
$v_{i+1}$ is a recorded parent of $v_i$. -/
theorem parent_relation_acyclic {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (v : V) :
    ¬ Relation.TransGen (ParentRel (dfs adj roots).parents) v v := by
  intro hcycle
  have hdecrease := transGen_rank_decreases
    (ParentRel (dfs adj roots).parents)
    (fun x => (dfs adj roots).preorder.idxOf x)
    (by
      intro child parent hparent
      exact idxOf_lt_of_before (preorder_nodup adj roots)
        (parent_before_child adj roots child parent hparent)) v v hcycle
  omega

/-- **DFS forest roots are scheduled roots.** Let $G$ be a finite directed graph given by ordered
adjacency lists, let $r$ be a list of root vertices, and let $v$ be a vertex. If $v$ is a forest
root of the left-first depth-first search of $G$ from $r$, then $v$ occurs in $r$. -/
theorem forestRoot_mem_roots {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (roots : List V) (root : V)
    (hroot : root ∈ (dfs adj roots).forestRoots) : root ∈ roots := by
  have hpre : root ∈ (dfs adj roots).preorder := (List.mem_filter.mp hroot).1
  obtain ⟨scheduled, hs, chain⟩ :=
    (final_inv adj roots).chains root (by simpa [dfs, finish] using hpre)
  rcases chain.cases_head with rfl | ⟨parent, hparent, _⟩
  · exact hs
  · exact absurd (by simpa [dfs, finish, ParentRel] using hparent)
      (forestRoot_has_no_parent adj roots root parent hroot)

/-- **Depth-first search of the whole graph.** For a directed graph $G$ with ordered adjacency
lists, the whole-graph traversal is the left-first depth-first search of $G$ whose roots are all
vertices of $G$, taken in the graph's fixed vertex enumeration order. -/
def dfsAll {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) : Traversal V :=
  dfs adj adj.vertices

/-- **Whole-graph DFS discovers every vertex.** For every finite directed graph $G$ given by
ordered adjacency lists and every vertex $v$ of $G$, $v$ occurs in the preorder of the whole-graph
depth-first search of $G$, that is, the left-first depth-first search of $G$ whose roots are all
vertices of $G$ in the graph's vertex order. -/
theorem mem_dfsAll_preorder {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (vertex : V) :
    vertex ∈ (dfsAll adj).preorder := by
  apply preorder_complete adj adj.vertices vertex
  exact ⟨vertex, adj.vertices_complete vertex, Relation.ReflTransGen.refl⟩

/-- **Whole-graph DFS finishes every vertex.** Let the vertices be hashable, with a Boolean equality
test that agrees with equality. For every finite directed graph $G$ given by ordered adjacency lists
and every vertex $v$ of $G$, $v$ occurs in the postorder of the whole-graph depth-first search of
$G$, that is, the left-first depth-first search of $G$ whose roots are all vertices of $G$ in the
graph's vertex order. -/
theorem mem_dfsAll_postorder {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (vertex : V) :
    vertex ∈ (dfsAll adj).postorder := by
  change vertex ∈ (dfs adj adj.vertices).postorder
  rw [mem_postorder_iff_reachable]
  exact ⟨vertex, adj.vertices_complete vertex, Relation.ReflTransGen.refl⟩

/-- **Whole-graph decreasing finish order.** For a directed graph $G$ with ordered adjacency
lists, the whole-graph decreasing finish order is the decreasing finish order of the left-first
depth-first search of $G$ whose roots are all vertices of $G$, taken in the graph's vertex
enumeration order; its vertices are listed from the latest finished to the earliest finished. -/
def decreasingFinishAll {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) : List V :=
  decreasingFinish adj adj.vertices

/-- **Whole-graph decreasing finish order contains every vertex.** For every finite directed graph
$G$ given by ordered adjacency lists and every vertex $v$ of $G$, $v$ occurs in the whole-graph
decreasing finish order of $G$, that is, the decreasing finish order of the left-first
depth-first search of $G$ whose roots are all vertices of $G$ in the graph's vertex order. -/
theorem mem_decreasingFinishAll {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) (vertex : V) :
    vertex ∈ decreasingFinishAll adj := by
  change vertex ∈ decreasingFinish adj adj.vertices
  rw [mem_decreasingFinish_iff_reachable]
  exact ⟨vertex, adj.vertices_complete vertex, Relation.ReflTransGen.refl⟩

/-- **Whole-graph decreasing finish order has no repeated vertices.** For every directed graph
$G$ with ordered adjacency lists, the whole-graph decreasing finish order of $G$ contains no
vertex twice. -/
theorem decreasingFinishAll_nodup {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]
    (adj : DirectedAdjacency V) : (decreasingFinishAll adj).Nodup := by
  exact decreasingFinish_nodup adj adj.vertices

end Cslib.Algorithms.Lean.DepthFirstSearch
