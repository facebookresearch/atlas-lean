/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Priority_Queue_Braun/Priority_Queue_Braun.thy` (Archive of Formal Proofs, entry
`Priority_Queue_Braun`, https://www.isa-afp.org/entries/Priority_Queue_Braun.html):
Copyright (c) Tobias Nipkow. All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Tobias Nipkow
-/

module

public import Mathlib.Data.Tree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.SplayTree
public import CSLibExt.Algorithms.Lean.DataStructures.CartesianTree
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Braun-tree priority queues

Persistent min-priority queues implemented with Braun trees. A Braun
tree is a binary tree in which, at every node, the left subtree has
the same numNodes as the right subtree or one element more
(`BraunTree.braun`); `CartesianTree.HeapOrdered` is the min-heap invariant (every
root is `≤` every element of both subtrees).

Operations defined here: `BraunTree.insert`, `BraunTree.delLeft` (delete
the leftmost element), `BraunTree.siftDown`, `BraunTree.delMin`, and
`BraunTree.isEmpty`; root access reuses `SplayTree.root?`. Correctness,
with the hypotheses each statement needs: `insert` adds one occurrence
(`mset_insert`, `size_insert`) and preserves `braun` and
`CartesianTree.HeapOrdered` (`braun_insert`, `heap_insert`); `delLeft`,
when it returns `some (x, t')`, removes one occurrence of `x`
(`delLeft_mset`), drops the numNodes by one, preserves `CartesianTree.HeapOrdered` / `braun` of
the remainder under the corresponding hypotheses on `t`, and does not
increase the height; for a `braun` parent `Node l a r`, `siftDown l a r` rebuilds a tree
with the same multiset and numNodes, and is a `braun` heap when `l`, `r`
are heaps (without the `braun` parent hypothesis the claims need not
hold: `siftDown Leaf a (Node Leaf b Leaf)` returns the singleton `a`,
dropping the right child); `delMin` on a non-empty `braun` tree removes
one occurrence of the root (`mset_delMin`), preserves `braun` / `CartesianTree.HeapOrdered`,
and drops the numNodes by one; `SplayTree.root?` on a non-empty heap is the minimum
of the multiset (`root?_eq_Min_mset`); and `isEmpty t = true ↔
msetTree t = 0` (`isEmpty_iff_mset_eq_zero`). `BraunTree.pq_spec`
discharges the priority-queue ADT.

Reference: T. Nipkow (ed.), *Functional Data Structures and Algorithms*
(ACM Books, 2025; text version of July 27, 2026), Chapter 16.

## Totality and decidability

`delLeft` returns `Option (α × BinaryTree α)`: `none` on `Leaf` (the
empty case is totalised explicitly). `SplayTree.root?` returns `Option α`.
`insert` / `siftDown` / the time functions need decidable `<` / `≤`.

`siftDown` is well-founded-recursive on `numNodes l + numNodes r`. The defining
equations leave the case
`siftDown (Node (Node l₁ x₁ r₁) x₂ r₂) a Leaf` uncovered; this
development totalises it to mirror the `Node`/`Node` case (compare with
`x₂` and recurse into `siftDown (Node l₁ x₁ r₁) a r₂`). The choice is
irrelevant to every proved lemma, because the gap case cannot satisfy
`braun`: it would require `numNodes l = 0 ∨ numNodes l = 1`, but the gap case
has `numNodes l ≥ 2`. The gap cases are proved by contradiction from
`braun`.

## Cost model

`BraunTree.T_insert`, `BraunTree.T_delLeft`, `BraunTree.T_siftDown` and
`BraunTree.T_delMin` count recursive-call steps: one per recursive
equation (the empty-tree equations count as their definitions state:
`T_insert` / `T_siftDown` count 1 on `Leaf`, `T_delLeft` / `T_delMin`
count 0), zero for non-recursive helpers. The bounds
(`T_insert_le`, `T_delLeft_le`, `T_siftDown_le`, `T_delMin_le`) are in
terms of `height`. Size computations, comparisons, allocation, and all
other overhead are excluded.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean.BraunTree

variable {α : Type u} [LinearOrder α]
open BinaryTree

/-- Multiset of the elements of a tree. -/
def msetTree : BinaryTree α → Multiset α
  | nil => 0
  | node a l r => {a} + msetTree l + msetTree r

omit [LinearOrder α] in
/-- Existing `BinaryTree` membership agrees with multiset membership:
    `x ∈ t ↔ x ∈ msetTree t`. -/
theorem mem_msetTree {t : BinaryTree α} {x : α} :
    x ∈ t ↔ x ∈ msetTree t := by
  induction t with
  | nil => simp [msetTree]
  | node a l r ihl ihr =>
      simp only [BinarySearchTree.mem_node, msetTree, Multiset.mem_add,
        Multiset.mem_singleton, ihl, ihr]
      tauto

/-- The empty tree is heap-ordered. -/
theorem heap_leaf : CartesianTree.HeapOrdered (Leaf : BinaryTree α) := trivial

/-- Bridge to the existing heap predicate in multiset form: a node is
    `CartesianTree.HeapOrdered` iff its root is `≤` every element of
    both child multisets and both children are heap-ordered. -/
theorem heap_node {l r : BinaryTree α} {a : α} :
    CartesianTree.HeapOrdered (Node l a r) ↔
      (∀ x ∈ msetTree l, a ≤ x) ∧ (∀ x ∈ msetTree r, a ≤ x) ∧
        CartesianTree.HeapOrdered l ∧ CartesianTree.HeapOrdered r := by
  constructor
  · rintro ⟨hl, hr, hall_l, hall_r⟩
    exact ⟨fun x hx =>
        BinarySearchTree.all_iff_forall_mem.mp hall_l x (mem_msetTree.mpr hx),
      fun x hx =>
        BinarySearchTree.all_iff_forall_mem.mp hall_r x (mem_msetTree.mpr hx),
      hl, hr⟩
  · rintro ⟨hl, hr, hheap_l, hheap_r⟩
    refine ⟨hheap_l, hheap_r, ?_, ?_⟩
    · rw [BinarySearchTree.all_iff_forall_mem]
      intro x hx
      exact hl x (mem_msetTree.mp hx)
    · rw [BinarySearchTree.all_iff_forall_mem]
      intro x hx
      exact hr x (mem_msetTree.mp hx)

/-- `Min_mset`: `Min (set_mset m)`, the minimum of a
    multiset, as an `Option` (`none` for the empty multiset).
    The `Option`
    totalisation makes that explicit. -/
def Min_mset (m : Multiset α) : Option α :=
  if h : m.toFinset.Nonempty then some (m.toFinset.min' h) else none

theorem Min_mset_empty : Min_mset (0 : Multiset α) = none := by
  simp [Min_mset]

theorem Min_mset_some {m : Multiset α} {a : α} (ha : a ∈ m)
    (hle : ∀ y ∈ m, a ≤ y) : Min_mset m = some a := by
  have hne : m.toFinset.Nonempty := ⟨a, Multiset.mem_toFinset.mpr ha⟩
  unfold Min_mset
  rw [dite_eq_left hne]
  congr 1
  rw [Finset.min'_eq_iff]
  exact ⟨Multiset.mem_toFinset.mpr ha, fun b hb => hle b (Multiset.mem_toFinset.mp hb)⟩

/-- The emptiness test of the priority-queue ADT: `isEmpty t` is
    `true` exactly for the empty tree. It is recorded here for
    completeness of the ADT discharge (`pq_spec`). -/
def isEmpty : BinaryTree α → Bool
  | nil => true
  | node _ _ _ => false

omit [LinearOrder α] in
theorem isEmpty_leaf : isEmpty (Leaf : BinaryTree α) = true := rfl

omit [LinearOrder α] in
theorem isEmpty_node (l r : BinaryTree α) (a : α) :
    isEmpty (Node l a r) = false := rfl

omit [LinearOrder α] in
/-- `isEmpty` is the emptiness test: it holds exactly when the tree's
    multiset is empty. -/
theorem isEmpty_iff_mset_eq_zero (t : BinaryTree α) :
    isEmpty t = true ↔ msetTree t = 0 := by
  cases t with
  | nil => simp [isEmpty, msetTree]
  | node a l r => simp [isEmpty, msetTree]

/-- Insertion. Inserts into the right (possibly smaller)
    child and swaps children to re-establish the Braun invariant. -/
def insert (a : α) : BinaryTree α → BinaryTree α
  | nil => Node Leaf a Leaf
  | node x l r =>
      if a < x then Node (insert x r) a l else Node (insert a r) x l

/-- Delete the leftmost element. Returns `none` on `Leaf`; otherwise removes
    and returns the leftmost element together with the remaining tree,
    swapping children along the way. -/
def delLeft : BinaryTree α → Option (α × BinaryTree α)
  | nil => none
  | node x Leaf r => some (x, r)
  | Node (Node l₁ x₁ r₁) x r =>
      match delLeft (Node l₁ x₁ r₁) with
      | some (y, l') => some (y, Node r x l')
      | none => none

omit [LinearOrder α] in
theorem delLeft_leaf : delLeft (Leaf : BinaryTree α) = none := rfl

omit [LinearOrder α] in
theorem delLeft_node_leaf (x : α) (r : BinaryTree α) :
    delLeft (Node Leaf x r) = some (x, r) := rfl

/-- Sift the element `a` down through the children `l`, `r`. An empty
    left child gives the singleton `a`. For `l = Node Leaf x u` and
    `r = Leaf`, return a two-node tree with the smaller of `a, x` at the
    root and the larger at its left child, without recursing; the
    supplied subtree `u` is ignored in that equation. In the remaining
    equations, keep `a` at the root when it is `≤` the relevant child
    root or roots; otherwise swap `a` with the chosen child root and
    recurse into that child. The result is defined for arbitrary `l`,
    `r` (see the totalisation note in the module header); its correctness needs the
    `braun` parent hypothesis (`siftDown_spec`). Well-founded recursion
    on `numNodes l + numNodes r` (the tighter measure
    `max (height l) (height r)` is used for the running-time bound in
    `T_siftDown_le` below). -/
def siftDown : BinaryTree α → α → BinaryTree α → BinaryTree α
  | Leaf, a, _ => Node Leaf a Leaf
  | Node Leaf x _, a, Leaf =>
      if a ≤ x then Node (Node Leaf x Leaf) a Leaf
      else Node (Node Leaf a Leaf) x Leaf
  | Node (Node l₁ x₁ r₁) x₂ r₂, a, Leaf =>
      if a ≤ x₂ then
        Node (Node (Node l₁ x₁ r₁) x₂ r₂) a Leaf
      else
        Node (siftDown (Node l₁ x₁ r₁) a r₂) x₂ Leaf
  | Node l₁ x₁ r₁, a, Node l₂ x₂ r₂ =>
      if a ≤ x₁ ∧ a ≤ x₂ then
        Node (Node l₁ x₁ r₁) a (Node l₂ x₂ r₂)
      else if x₁ ≤ x₂ then
        Node (siftDown l₁ a r₁) x₁ (Node l₂ x₂ r₂)
      else
        Node (Node l₁ x₁ r₁) x₂ (siftDown l₂ a r₂)
termination_by l _ r => numNodes l + numNodes r
decreasing_by
  all_goals simp only [numNodes]
  all_goals omega

/-- Deletion of the minimum: extract the leftmost element
    with `delLeft` and let it sift down. -/
def delMin : BinaryTree α → BinaryTree α
  | nil => Leaf
  | node _ Leaf _ => Leaf
  | Node (Node l₁ x₁ r₁) _ r =>
      match delLeft (Node l₁ x₁ r₁) with
      | some (y, l') => siftDown r y l'
      | none => Leaf

theorem delMin_leaf : delMin (Leaf : BinaryTree α) = Leaf := rfl

theorem delMin_node_leaf (x : α) (r : BinaryTree α) :
    delMin (Node Leaf x r) = Leaf := rfl

/-! ### Correctness of `insert` -/

/-- Insertion adds one node: `numNodes (insert a t) = numNodes t + 1`. -/
theorem size_insert (a : α) (t : BinaryTree α) : numNodes (insert a t) = numNodes t + 1 := by
  induction t generalizing a with
  | nil => rfl
  | node x l r ihl ihr =>
      simp only [insert]
      split_ifs with h
      · simp only [numNodes, ihr]; omega
      · simp only [numNodes, ihr]; omega

/-- Insertion adds one occurrence: `msetTree (insert a t) = {a} + msetTree t`. -/
theorem mset_insert (a : α) (t : BinaryTree α) :
    msetTree (insert a t) = {a} + msetTree t := by
  induction t generalizing a with
  | nil => simp [insert, msetTree]
  | node x l r ihl ihr =>
      simp only [insert]
      split_ifs with h
      · simp only [msetTree, ihr]; ac_rfl
      · simp only [msetTree, ihr]; ac_rfl

/-- Insertion preserves `braun`: if `braun t`, then `braun (insert a t)`. -/
theorem braun_insert {t : BinaryTree α} (a : α) (ht : braun t) : braun (insert a t) := by
  induction t generalizing a with
  | nil => exact ⟨Or.inl rfl, trivial, trivial⟩
  | node x l r ihl ihr =>
      rw [braun_node] at ht
      obtain ⟨hsize, hbl, hbr⟩ := ht
      simp only [insert]
      split_ifs with h
      · rw [braun_node]
        refine ⟨?_, ihr x hbr, hbl⟩
        rw [size_insert]
        rcases hsize with hs | hs <;> omega
      · rw [braun_node]
        refine ⟨?_, ihr a hbr, hbl⟩
        rw [size_insert]
        rcases hsize with hs | hs <;> omega

/-- Insertion preserves heap order: if `t` is
    `CartesianTree.HeapOrdered`, so is `insert a t`. -/
theorem heap_insert {t : BinaryTree α} (a : α) (ht : CartesianTree.HeapOrdered t) :
    CartesianTree.HeapOrdered (insert a t) := by
  induction t generalizing a with
  | nil =>
      simp only [insert]
      rw [heap_node]
      refine ⟨?_, ?_, trivial, trivial⟩ <;> simp [msetTree]
  | node x l r ihl ihr =>
      rw [heap_node] at ht
      obtain ⟨hxl, hxr, hhl, hhr⟩ := ht
      simp only [insert]
      split_ifs with h
      · rw [heap_node]
        have h1 : CartesianTree.HeapOrdered (insert x r) := ihr x hhr
        have hm : ∀ y ∈ msetTree (insert x r), a ≤ y := by
          intro y hy
          rw [mset_insert] at hy
          simp only [Multiset.mem_add, Multiset.mem_singleton] at hy
          rcases hy with rfl | hy
          · exact le_of_lt h
          · exact le_trans (le_of_lt h) (hxr y hy)
        refine ⟨hm, ?_, h1, hhl⟩
        intro y hy
        exact le_trans (le_of_lt h) (hxl y hy)
      · rw [heap_node]
        have h1 : CartesianTree.HeapOrdered (insert a r) := ihr a hhr
        have hxa : x ≤ a := le_of_not_gt h
        have hm : ∀ y ∈ msetTree (insert a r), x ≤ y := by
          intro y hy
          rw [mset_insert] at hy
          simp only [Multiset.mem_add, Multiset.mem_singleton] at hy
          rcases hy with rfl | hy
          · exact hxa
          · exact hxr y hy
        exact ⟨hm, hxl, h1, hhl⟩


/-! ### Correctness of `delLeft` -/

omit [LinearOrder α] in
/-- `delLeft t` returns `some` pair for every non-empty tree `t`. -/
theorem delLeft_some_of_ne_leaf {t : BinaryTree α} (ht : t ≠ Leaf) :
    ∃ x t', delLeft t = some (x, t') := by
  induction t with
  | nil => exact absurd rfl ht
  | node c l r ih =>
      cases l with
      | nil => exact ⟨c, r, rfl⟩
      | node x₁ l₁ r₁ =>
          obtain ⟨y, l', hdl⟩ := ih (by simp)
          exact ⟨y, Node r c l', by simp [delLeft, hdl]⟩

/-- Combined specification of `delLeft`: when `delLeft t = some (x, t')`,
    `msetTree t = {x} + msetTree t'`, `numNodes t = numNodes t' + 1`,
    `CartesianTree.HeapOrdered t → CartesianTree.HeapOrdered t'`, and
    `braun t → braun t'`. The corresponding
    corollaries below are its projections; the height law is proved
    separately without an order. -/
theorem delLeft_spec {t : BinaryTree α} {x : α} {t' : BinaryTree α}
    (h : delLeft t = some (x, t')) :
    msetTree t = {x} + msetTree t' ∧ numNodes t = numNodes t' + 1 ∧
    (CartesianTree.HeapOrdered t → CartesianTree.HeapOrdered t') ∧ (braun t → braun t') := by
  induction t generalizing x t' with
  | nil => simp [delLeft] at h
  | node c l r ih =>
      cases l with
      | nil =>
          simp only [delLeft] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [msetTree]
          · simp [numNodes]
          · intro hh; rw [heap_node] at hh; exact hh.2.2.2
          · intro hb; rw [braun_node] at hb; exact hb.2.2
      | node x₁ l₁ r₁ =>
          cases hdl : delLeft (Node l₁ x₁ r₁) with
          | none => simp [delLeft, hdl] at h
          | some p =>
              obtain ⟨y, l'⟩ := p
              have hdl' : delLeft (Node l₁ x₁ r₁) = some (y, l') := hdl
              have ihspec := ih hdl'
              obtain ⟨ihmset, ihsize, ihheap, ihbraun⟩ := ihspec
              simp only [delLeft, hdl] at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
              refine ⟨?_, ?_, ?_, ?_⟩
              · have h1 : msetTree (Node (Node l₁ x₁ r₁) c r)
                    = {c} + msetTree (Node l₁ x₁ r₁) + msetTree r := rfl
                have h2 : msetTree (Node r c l') = {c} + msetTree r + msetTree l' := rfl
                rw [h1, ihmset, h2]
                ac_rfl
              · have h1 : numNodes (Node (Node l₁ x₁ r₁) c r)
                    = numNodes (Node l₁ x₁ r₁) + numNodes r + 1 := rfl
                have h2 : numNodes (Node r c l') = numNodes r + numNodes l' + 1 := rfl
                simp only [Node] at h1 h2 ⊢
                omega
              · intro hh
                rw [heap_node] at hh
                obtain ⟨hcl, hcr, hhl, hhr⟩ := hh
                have hhl' : CartesianTree.HeapOrdered (Node l₁ x₁ r₁) := hhl
                rw [heap_node] at hhl'
                obtain ⟨_, _, hhl1, hhr1⟩ := hhl'
                have hl'heap : CartesianTree.HeapOrdered l' := ihheap hhl
                rw [heap_node]
                refine ⟨hcr, ?_, hhr, hl'heap⟩
                intro z hz
                have hz_in : z ∈ msetTree (Node l₁ x₁ r₁) := by
                  rw [ihmset]
                  exact (Multiset.mem_add).mpr (Or.inr hz)
                exact hcl z hz_in
              · intro hb
                rw [braun_node] at hb
                obtain ⟨hsize, hbl, hbr⟩ := hb
                have hbl' : braun (Node l₁ x₁ r₁) := hbl
                rw [braun_node] at hbl'
                obtain ⟨hsize1, hb1, hbr1⟩ := hbl'
                have hl'braun : braun l' := ihbraun hbl
                rw [braun_node]
                refine ⟨?_, hbr, hl'braun⟩
                -- numNodes r = numNodes l' ∨ numNodes r = numNodes l' + 1, from
                -- numNodes (Node l₁..) = numNodes r ∨ = numNodes r + 1
                -- and numNodes l' + 1 = numNodes (Node l₁..)
                have hsz : numNodes (Node l₁ x₁ r₁) = numNodes l' + 1 := by
                  rw [ihsize]
                simp only [Node] at hsize hsz
                omega

/-- The plus form: the multiset of the tree is the removed element
    plus the multiset of the remaining tree. -/
theorem delLeft_mset {t : BinaryTree α} {x : α} {t' : BinaryTree α}
    (h : delLeft t = some (x, t')) : msetTree t = {x} + msetTree t' :=
  (delLeft_spec h).1

/-- Deleting the leftmost element drops the numNodes by one:
    `numNodes t = numNodes t' + 1` when `delLeft t = some (x, t')`. -/
theorem delLeft_size {t : BinaryTree α} {x : α} {t' : BinaryTree α}
    (h : delLeft t = some (x, t')) : numNodes t = numNodes t' + 1 :=
  (delLeft_spec h).2.1

/-- Deleting the leftmost element preserves the heap invariant: if
    `CartesianTree.HeapOrdered t` and `delLeft t = some (x, t')` then
    `CartesianTree.HeapOrdered t'`. -/
theorem delLeft_heap {t : BinaryTree α} {x : α} {t' : BinaryTree α}
    (h : delLeft t = some (x, t')) (ht : CartesianTree.HeapOrdered t) :
    CartesianTree.HeapOrdered t' :=
  (delLeft_spec h).2.2.1 ht

/-- Deleting the leftmost element preserves `braun`: if `braun t` and `delLeft t = some (x, t')`
    then `braun t'`. -/
theorem delLeft_braun {t : BinaryTree α} {x : α} {t' : BinaryTree α}
    (h : delLeft t = some (x, t')) (ht : braun t) : braun t' :=
  (delLeft_spec h).2.2.2 ht

omit [LinearOrder α] in
/-- Deleting the leftmost element does not increase the height: `height t' ≤ height t` when
    `delLeft t = some (x, t')`. -/
theorem delLeft_height {t : BinaryTree α} {x : α} {t' : BinaryTree α}
    (h : delLeft t = some (x, t')) : height t' ≤ height t := by
  induction t generalizing x t' with
  | nil => simp [delLeft] at h
  | node c l r ih =>
      cases l with
      | nil =>
          simp only [delLeft] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          simp [height]
      | node x₁ l₁ r₁ =>
          cases hdl : delLeft (Node l₁ x₁ r₁) with
          | none => simp [delLeft, hdl] at h
          | some p =>
              obtain ⟨y, l'⟩ := p
              have hdl' : delLeft (Node l₁ x₁ r₁) = some (y, l') := hdl
              have ihheight := ih hdl'
              simp only [delLeft, hdl] at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
              have h1 : height (Node (Node l₁ x₁ r₁) c r)
                  = max (height (Node l₁ x₁ r₁)) (height r) + 1 := rfl
              have h2 : height (Node r c l')
                  = max (height r) (height l') + 1 := rfl
              simp only [Node] at h1 h2 ihheight ⊢
              omega

/-- The minus form of `delLeft_mset`: the removed element `x` occurs in
    `msetTree t`, and `msetTree t' = msetTree t - {x}`. If `x` occurs
    more than once, one occurrence remains in `t'`. -/
theorem delLeft_mset_sub {t : BinaryTree α} {x : α} {t' : BinaryTree α}
    (h : delLeft t = some (x, t')) :
    x ∈ msetTree t ∧ msetTree t' = msetTree t - {x} := by
  constructor
  · rw [delLeft_mset h]
    exact (Multiset.mem_add).mpr (Or.inl (Multiset.mem_singleton.mpr rfl))
  · rw [delLeft_mset h, add_tsub_cancel_left]

/-- The set version of `delLeft_mset`: `{y | y ∈ t} = {x} ∪ {y | y ∈ t'}`.
    This does not say `x` leaves the set: if `x` also occurs in `t'`, it
    remains in `{y | y ∈ t'}`. -/
theorem delLeft_set {t : BinaryTree α} {x : α} {t' : BinaryTree α}
    (h : delLeft t = some (x, t')) :
    {y | y ∈ t} = ({x} : Set α) ∪ {y | y ∈ t'} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  rw [mem_msetTree, delLeft_mset h]
  simp [mem_msetTree]

/-- Insertion, at the level of element sets: inserting `a` adds `a` to the set. -/
theorem set_insert (a : α) (t : BinaryTree α) :
    {y | y ∈ insert a t} = ({a} : Set α) ∪ {y | y ∈ t} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  rw [mem_msetTree, mset_insert]
  simp [mem_msetTree]



/-! ### Helper: the root of a heap is `≤` every element of the tree -/

theorem heap_root_le {l r : BinaryTree α} {a : α} (h : CartesianTree.HeapOrdered (Node l a r)) :
    ∀ y ∈ msetTree (Node l a r), a ≤ y := by
  rw [heap_node] at h
  obtain ⟨h1, h2, _, _⟩ := h
  intro y hy
  simp only [msetTree, Multiset.mem_add, Multiset.mem_singleton] at hy
  rcases hy with (rfl | hy) | hy
  · exact le_refl _
  · exact h1 y hy
  · exact h2 y hy
/-- On a non-empty heap, `SplayTree.root?` is the minimum of the multiset of
    elements: if `CartesianTree.HeapOrdered t` and `t ≠ Leaf` then
    `SplayTree.root? t = Min_mset (msetTree t)`. -/
theorem root?_eq_Min_mset {t : BinaryTree α} (ht : CartesianTree.HeapOrdered t) (hne : t ≠ Leaf) :
    SplayTree.root? t = Min_mset (msetTree t) := by
  cases t with
  | nil => exact absurd rfl hne
  | node a l r =>
      have ha : a ∈ msetTree (Node l a r) := by simp [msetTree]
      have hle : ∀ y ∈ msetTree (Node l a r), a ≤ y := heap_root_le ht
      exact (Min_mset_some ha hle).symm


/-! ### Correctness of `siftDown` -/

/-- Combined specification of `siftDown`: for a `braun` node `Node l a r`,
    `siftDown l a r` has numNodes `numNodes l + numNodes r + 1`, is `braun`, has
    multiset `{a} + (msetTree l + msetTree r)`, and is a heap whenever
    `l` and `r` are heaps. The corollaries below are its projections. -/
theorem siftDown_spec {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (hbraun : braun (Node l a r)) :
    numNodes (siftDown l a r) = numNodes l + numNodes r + 1 ∧
    braun (siftDown l a r) ∧
    msetTree (siftDown l a r) = {a} + (msetTree l + msetTree r) ∧
    (CartesianTree.HeapOrdered l → CartesianTree.HeapOrdered r →
      CartesianTree.HeapOrdered (siftDown l a r)) := by
  induction l, a, r using siftDown.induct with
  | case1 a x =>
      rw [braun_node] at hbraun
      have hsize0 : numNodes x = 0 := by
        have hb := hbraun.1
        simp only [numNodes] at hb
        omega
      have hx : x = Leaf := by
        cases x with
        | nil => rfl
        | node y l' r' => simp [numNodes] at hsize0
      subst hx
      have hsd : siftDown (Leaf : BinaryTree α) a Leaf
          = Node Leaf a Leaf := by simp [siftDown]
      rw [hsd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [numNodes]
      · rw [braun_node]; exact ⟨Or.inl rfl, trivial, trivial⟩
      · simp [msetTree]
      · intro _ _
        rw [heap_node]
        refine ⟨?_, ?_, trivial, trivial⟩ <;> intro y hy <;> simp [msetTree] at hy
  | case2 x a a1 hle =>
      rw [braun_node] at hbraun
      have hsize0 : numNodes a = 0 := by
        have hb := hbraun.1
        simp only [numNodes] at hb
        omega
      have ha : a = Leaf := by
        cases a with
        | nil => rfl
        | node y l' r' => simp [numNodes] at hsize0
      subst ha
      have hsd : siftDown (Node Leaf x Leaf) a1 Leaf
          = Node (Node Leaf x Leaf) a1 Leaf := by
        simp [siftDown, hle]
      rw [hsd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [numNodes]
      · rw [braun_node]
        refine ⟨Or.inr rfl, ?_, trivial⟩
        rw [braun_node]; exact ⟨Or.inl rfl, trivial, trivial⟩
      · have m1 : msetTree (Node (Node Leaf x Leaf)
              a1 Leaf)
            = {a1} + msetTree (Node Leaf x Leaf)
              + msetTree Leaf := rfl
        have m2 : msetTree (Node Leaf x Leaf)
            = {x} + msetTree Leaf + msetTree Leaf := rfl
        rw [m1, m2]; ac_rfl
      · intro hl _
        rw [heap_node]
        refine ⟨?_, ?_, hl, trivial⟩
        · intro y hy
          have hyx : y = x := by simpa [msetTree] using hy
          subst hyx; exact hle
        · intro y hy; simp [msetTree] at hy
  | case3 x a a1 hle =>
      rw [braun_node] at hbraun
      have hsize0 : numNodes a = 0 := by
        have hb := hbraun.1
        simp only [numNodes] at hb
        omega
      have ha : a = Leaf := by
        cases a with
        | nil => rfl
        | node y l' r' => simp [numNodes] at hsize0
      subst ha
      have hxa : x ≤ a1 := le_of_lt (lt_of_not_ge hle)
      have hsd : siftDown (Node Leaf x Leaf) a1 Leaf
          = Node (Node Leaf a1 Leaf) x Leaf := by
        simp [siftDown, hle]
      rw [hsd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [numNodes]
      · rw [braun_node]
        refine ⟨Or.inr rfl, ?_, trivial⟩
        rw [braun_node]; exact ⟨Or.inl rfl, trivial, trivial⟩
      · have m1 : msetTree (Node (Node Leaf a1 Leaf)
              x Leaf)
            = {x} + msetTree (Node Leaf a1 Leaf)
              + msetTree Leaf := rfl
        have m2 : msetTree (Node Leaf a1 Leaf)
            = {a1} + msetTree Leaf + msetTree Leaf := rfl
        have m3 : msetTree (Node Leaf x Leaf)
            = {x} + msetTree Leaf + msetTree Leaf := rfl
        rw [m1, m2, m3]; ac_rfl
      · intro _ _
        rw [heap_node]
        refine ⟨?_, ?_, ?_, trivial⟩
        · intro y hy
          have hya : y = a1 := by simpa [msetTree] using hy
          subst hya; exact hxa
        · intro y hy; simp [msetTree] at hy
        · rw [heap_node]
          refine ⟨?_, ?_, trivial, trivial⟩ <;> intro y hy <;> simp [msetTree] at hy
  | case4 x₂ x₁ l₁ r₁ r₂ a hle =>
      rw [braun_node] at hbraun
      exfalso
      have hb := hbraun.1
      simp only [numNodes] at hb
      omega
  | case5 x₂ x₁ l₁ r₁ r₂ a hle ih =>
      rw [braun_node] at hbraun
      exfalso
      have hb := hbraun.1
      simp only [numNodes] at hb
      omega
  | case6 x₁ l₁ r₁ a x₂ l₂ r₂ hle =>
      obtain ⟨hsize, hbl, hbr⟩ := hbraun
      have hsd : siftDown (Node l₁ x₁ r₁) a (Node l₂ x₂ r₂)
          = Node (Node l₁ x₁ r₁) a (Node l₂ x₂ r₂) := by
        simp [siftDown, hle]
      rw [hsd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rfl
      · rw [braun_node]; exact ⟨hsize, hbl, hbr⟩
      · have h1 : msetTree (Node (Node l₁ x₁ r₁) a (Node l₂ x₂ r₂))
            = {a} + msetTree (Node l₁ x₁ r₁) + msetTree (Node l₂ x₂ r₂) := rfl
        rw [h1, add_assoc]
      · intro hl hr
        rw [heap_node]
        have bound_l : ∀ y ∈ msetTree (Node l₁ x₁ r₁), a ≤ y := by
          intro y hy
          exact le_trans hle.1 (heap_root_le hl y hy)
        have bound_r : ∀ y ∈ msetTree (Node l₂ x₂ r₂), a ≤ y := by
          intro y hy
          exact le_trans hle.2 (heap_root_le hr y hy)
        exact ⟨bound_l, bound_r, hl, hr⟩
  | case7 x₁ l₁ r₁ a x₂ l₂ r₂ hle h12 ih =>
      obtain ⟨hsize, hbl, hbr⟩ := hbraun
      have hb1 : braun (Node l₁ a r₁) := by
        rw [braun_node] at hbl
        rw [braun_node]
        exact ⟨hbl.1, hbl.2.1, hbl.2.2⟩
      obtain ⟨ihsize, ihbraun, ihmset, ihheap⟩ := ih hb1
      have hsd : siftDown (Node l₁ x₁ r₁) a (Node l₂ x₂ r₂)
          = Node (siftDown l₁ a r₁) x₁ (Node l₂ x₂ r₂) := by
        simp [siftDown, hle, h12]
      rw [hsd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : numNodes (Node (siftDown l₁ a r₁) x₁ (Node l₂ x₂ r₂))
            = numNodes (siftDown l₁ a r₁) + numNodes (Node l₂ x₂ r₂) + 1 := rfl
        have h2 : numNodes (Node l₁ x₁ r₁) = numNodes l₁ + numNodes r₁ + 1 := rfl
        have h3 : numNodes (Node l₂ x₂ r₂) = numNodes l₂ + numNodes r₂ + 1 := rfl
        simp only [Node] at h1 h2 h3 ⊢
        rcases hsize with hs | hs <;> omega
      · rw [braun_node]
        refine ⟨?_, ihbraun, hbr⟩
        have h1 : numNodes (siftDown l₁ a r₁) = numNodes l₁ + numNodes r₁ + 1 := ihsize
        have h2 : numNodes (Node l₂ x₂ r₂) = numNodes l₂ + numNodes r₂ + 1 := rfl
        have h3 : numNodes (Node l₁ x₁ r₁) = numNodes l₁ + numNodes r₁ + 1 := rfl
        simp only [Node] at h1 h2 h3 ⊢
        rcases hsize with hs | hs <;> omega
      · have m1 : msetTree (Node (siftDown l₁ a r₁) x₁ (Node l₂ x₂ r₂))
            = {x₁} + msetTree (siftDown l₁ a r₁) + msetTree (Node l₂ x₂ r₂) := rfl
        have m2 : msetTree (Node l₁ x₁ r₁) = {x₁} + msetTree l₁ + msetTree r₁ := rfl
        have m3 : msetTree (Node l₂ x₂ r₂) = {x₂} + msetTree l₂ + msetTree r₂ := rfl
        rw [m1, ihmset, m2, m3]
        ac_rfl
      · intro hl hr
        have hl' := hl; rw [heap_node] at hl'
        obtain ⟨hl1, hl2, hhl1, hhr1⟩ := hl'
        have hsift_heap : CartesianTree.HeapOrdered (siftDown l₁ a r₁) := ihheap hhl1 hhr1
        have hxa : x₁ ≤ a := le_of_not_gt (fun h => hle ⟨le_of_lt h, le_trans (le_of_lt h) h12⟩)
        rw [heap_node]
        refine ⟨?_, ?_, hsift_heap, hr⟩
        · intro y hy
          rw [ihmset] at hy
          simp only [Multiset.mem_add, Multiset.mem_singleton] at hy
          rcases hy with rfl | (hy | hy)
          · exact hxa
          · exact hl1 y hy
          · exact hl2 y hy
        · intro y hy
          exact le_trans h12 (heap_root_le hr y hy)
  | case8 x₁ l₁ r₁ a x₂ l₂ r₂ hle h12 ih =>
      obtain ⟨hsize, hbl, hbr⟩ := hbraun
      have hb2 : braun (Node l₂ a r₂) := by
        rw [braun_node] at hbr
        rw [braun_node]
        exact ⟨hbr.1, hbr.2.1, hbr.2.2⟩
      obtain ⟨ihsize, ihbraun, ihmset, ihheap⟩ := ih hb2
      have hsd : siftDown (Node l₁ x₁ r₁) a (Node l₂ x₂ r₂)
          = Node (Node l₁ x₁ r₁) x₂ (siftDown l₂ a r₂) := by
        simp [siftDown, hle, h12]
      rw [hsd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : numNodes (Node (Node l₁ x₁ r₁) x₂ (siftDown l₂ a r₂))
            = numNodes (Node l₁ x₁ r₁) + numNodes (siftDown l₂ a r₂) + 1 := rfl
        have h2 : numNodes (Node l₁ x₁ r₁) = numNodes l₁ + numNodes r₁ + 1 := rfl
        have h3 : numNodes (Node l₂ x₂ r₂) = numNodes l₂ + numNodes r₂ + 1 := rfl
        simp only [Node] at h1 h2 h3 ⊢
        rcases hsize with hs | hs <;> omega
      · rw [braun_node]
        refine ⟨?_, hbl, ihbraun⟩
        have h1 : numNodes (siftDown l₂ a r₂) = numNodes l₂ + numNodes r₂ + 1 := ihsize
        have h2 : numNodes (Node l₁ x₁ r₁) = numNodes l₁ + numNodes r₁ + 1 := rfl
        have h3 : numNodes (Node l₂ x₂ r₂) = numNodes l₂ + numNodes r₂ + 1 := rfl
        simp only [Node] at h1 h2 h3 ⊢
        rcases hsize with hs | hs <;> omega
      · have m1 : msetTree (Node (Node l₁ x₁ r₁) x₂ (siftDown l₂ a r₂))
            = {x₂} + msetTree (Node l₁ x₁ r₁) + msetTree (siftDown l₂ a r₂) := rfl
        have m2 : msetTree (Node l₁ x₁ r₁) = {x₁} + msetTree l₁ + msetTree r₁ := rfl
        have m3 : msetTree (Node l₂ x₂ r₂) = {x₂} + msetTree l₂ + msetTree r₂ := rfl
        rw [m1, ihmset, m2, m3]
        ac_rfl
      · intro hl hr
        have hr' := hr; rw [heap_node] at hr'
        obtain ⟨hr1, hr2, hhr1, hhr2⟩ := hr'
        have hsift_heap : CartesianTree.HeapOrdered (siftDown l₂ a r₂) := ihheap hhr1 hhr2
        have hx21 : x₂ ≤ x₁ := le_of_not_ge h12
        have hx2a : x₂ ≤ a :=
          le_of_not_gt (fun h => hle ⟨le_trans (le_of_lt h) hx21, le_of_lt h⟩)
        rw [heap_node]
        refine ⟨?_, ?_, hl, hsift_heap⟩
        · intro y hy
          exact le_trans hx21 (heap_root_le hl y hy)
        · intro y hy
          rw [ihmset] at hy
          simp only [Multiset.mem_add, Multiset.mem_singleton] at hy
          rcases hy with rfl | (hy | hy)
          · exact hx2a
          · exact hr1 y hy
          · exact hr2 y hy



/-- Sifting down preserves the numNodes:
    `numNodes (siftDown l a r) = numNodes l + numNodes r + 1` when `Node l
    a r` is `braun`. -/
theorem size_siftDown {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (h : braun (Node l a r)) :
    numNodes (siftDown l a r) = numNodes l + numNodes r + 1 :=
  (siftDown_spec h).1

/-- Sifting down preserves `braun`: `siftDown l a r` is `braun` when `Node l a r` is `braun`. -/
theorem braun_siftDown {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (h : braun (Node l a r)) : braun (siftDown l a r) :=
  (siftDown_spec h).2.1

/-- Sifting down preserves the multiset: `msetTree (siftDown l a r) = {a} + (msetTree l +
    msetTree r)` when `Node l a r` is `braun`. -/
theorem mset_siftDown {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (h : braun (Node l a r)) :
    msetTree (siftDown l a r) = {a} + (msetTree l + msetTree r) :=
  (siftDown_spec h).2.2.1

/-- Sifting down preserves the heap invariant: `siftDown l a r` is a heap when `Node l a r` is
    `braun` and `l`, `r` are heaps. -/
theorem heap_siftDown {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (h : braun (Node l a r)) (hl : CartesianTree.HeapOrdered l) (hr : CartesianTree.HeapOrdered r) :
    CartesianTree.HeapOrdered (siftDown l a r) :=
  (siftDown_spec h).2.2.2 hl hr

/-- Sifting down preserves the element set:
    `{y | y ∈ siftDown l a r} = {a} ∪ ({y | y ∈ l} ∪ {y | y ∈ r})` when
    `Node l a r` is `braun`. -/
theorem set_siftDown {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (h : braun (Node l a r)) :
    {y | y ∈ siftDown l a r} = ({a} : Set α) ∪ ({y | y ∈ l} ∪ {y | y ∈ r}) := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  rw [mem_msetTree, mset_siftDown h]
  simp [mem_msetTree]

/-! ### Correctness of `delMin` -/

/-- If `Node l c r` is `braun` and `delLeft l = some (y, l')`, then the
    node `Node r y l'` built by `delMin`'s sift-down step is `braun`.
    Used in `braun_delMin` and `heap_delMin`. -/
theorem braun_siftDown_arg {l : BinaryTree α} {c : α} {r : BinaryTree α} {y : α} {l' : BinaryTree α}
    (hbraun : braun (Node l c r)) (hdl : delLeft l = some (y, l')) :
    braun (Node r y l') := by
  cases l with
  | nil => simp [delLeft] at hdl
  | node x₁ l₁ r₁ =>
      obtain ⟨hsize, hbl, hbr⟩ := hbraun
      have hl' : braun l' := delLeft_braun hdl hbl
      rw [braun_node]
      refine ⟨?_, hbr, hl'⟩
      have hsz : numNodes (Node l₁ x₁ r₁) = numNodes l' + 1 := delLeft_size hdl
      simp only [Node] at hsize hsz
      rcases hsize with hs | hs <;> omega

/-- `delMin` preserves `braun`: `braun (delMin t)` when `braun t` (on `Leaf`, `delMin` is the
    identity). -/
theorem braun_delMin {t : BinaryTree α} (ht : braun t) : braun (delMin t) := by
  cases t with
  | nil => exact trivial
  | node c l r =>
      cases l with
      | nil => exact trivial
      | node x₁ l₁ r₁ =>
          cases hdl : delLeft (Node l₁ x₁ r₁) with
          | none =>
              have hsd : delMin (Node (Node l₁ x₁ r₁) c r)
                  = Leaf := by
                simp [delMin, hdl]
              rw [hsd]; exact trivial
          | some p =>
              obtain ⟨y, l'⟩ := p
              have hdl' : delLeft (Node l₁ x₁ r₁) = some (y, l') := hdl
              have hs : braun (Node r y l') := braun_siftDown_arg ht hdl'
              have hsd : delMin (Node (Node l₁ x₁ r₁) c r)
                  = siftDown r y l' := by simp [delMin, hdl]
              rw [hsd]
              exact braun_siftDown hs

/-- `delMin` preserves the heap invariant:
    `CartesianTree.HeapOrdered (delMin t)` when
    `CartesianTree.HeapOrdered t` and `braun t`. -/
theorem heap_delMin {t : BinaryTree α} (hheap : CartesianTree.HeapOrdered t) (hbraun : braun t) :
    CartesianTree.HeapOrdered (delMin t) := by
  cases t with
  | nil => exact trivial
  | node c l r =>
      cases l with
      | nil => exact trivial
      | node x₁ l₁ r₁ =>
          cases hdl : delLeft (Node l₁ x₁ r₁) with
          | none =>
              have hsd : delMin (Node (Node l₁ x₁ r₁) c r)
                  = Leaf := by
                simp [delMin, hdl]
              rw [hsd]; exact trivial
          | some p =>
              obtain ⟨y, l'⟩ := p
              have hdl' : delLeft (Node l₁ x₁ r₁) = some (y, l') := hdl
              have hs : braun (Node r y l') := braun_siftDown_arg hbraun hdl'
              have hsd : delMin (Node (Node l₁ x₁ r₁) c r)
                  = siftDown r y l' := by simp [delMin, hdl]
              rw [hsd]
              rw [heap_node] at hheap
              obtain ⟨_, _, hhl, hhr⟩ := hheap
              have hl' : CartesianTree.HeapOrdered l' := delLeft_heap hdl' hhl
              exact heap_siftDown hs hhr hl'

/-- In root form: if `t = Node l a r` is `braun`, then
    `msetTree (delMin t) = msetTree t - {a}`: exactly one occurrence of
    the root is removed. The root form (quantified over `l`, `a`, `r` with
    `t = Node l a r`) lets `mset_delMin_root?` identify the removed
    element with `SplayTree.root? t`. -/
theorem mset_delMin {t : BinaryTree α} (hbraun : braun t) :
    ∀ l a r, t = Node l a r →
      msetTree (delMin t) = msetTree t - {a} := by
  intro l a r hteq
  subst hteq
  cases l with
  | nil =>
      obtain ⟨hsize, _, _⟩ := hbraun
      have hr0 : numNodes r = 0 := by
        simp only [numNodes] at hsize
        rcases hsize with hs | hs <;> omega
      have hr : r = Leaf := by
        cases r with
        | nil => rfl
        | node y l' r' => simp [numNodes] at hr0
      subst hr
      rw [delMin_node_leaf]
      simp [msetTree]
  | node x₁ l₁ r₁ =>
      cases hdl : delLeft (Node l₁ x₁ r₁) with
      | none =>
          obtain ⟨y, l', hdl'⟩ := delLeft_some_of_ne_leaf
            (show (Node l₁ x₁ r₁ : BinaryTree α) ≠ Leaf by simp)
          rw [hdl'] at hdl; contradiction
      | some p =>
          obtain ⟨y, l'⟩ := p
          have hdl' : delLeft (Node l₁ x₁ r₁) = some (y, l') := hdl
          have hs : braun (Node r y l') := braun_siftDown_arg hbraun hdl'
          have hsd : delMin (Node (Node l₁ x₁ r₁) a r)
              = siftDown r y l' := by simp [delMin, hdl]
          rw [hsd, mset_siftDown hs]
          have hdelm : msetTree (Node l₁ x₁ r₁) = {y} + msetTree l' :=
            delLeft_mset hdl'
          have h1 : msetTree (Node (Node l₁ x₁ r₁) a r)
              = {a} + msetTree (Node l₁ x₁ r₁) + msetTree r := rfl
          rw [h1, hdelm]
          rw [show ({a} + ({y} + msetTree l') + msetTree r)
              = {a} + (({y} + msetTree l') + msetTree r) from by ac_rfl]
          rw [add_tsub_cancel_left]
          ac_rfl

/-- The element `delMin` deletes is `SplayTree.root? t`: for a non-empty
    `braun` tree there is `a` with `SplayTree.root? t = some a` and
    `msetTree (delMin t) = msetTree t - {a}`. -/
theorem mset_delMin_root? {t : BinaryTree α} (hbraun : braun t) (ht : t ≠ Leaf) :
    ∃ a, SplayTree.root? t = some a ∧ msetTree (delMin t) = msetTree t - {a} := by
  cases t with
  | nil => exact absurd rfl ht
  | node a l r =>
      exact ⟨a, rfl, mset_delMin hbraun l a r rfl⟩

/-- `delMin` removes exactly one element:
    `numNodes (delMin t) = numNodes t - 1` when `t` is `braun`. No
    non-emptiness hypothesis is needed: on `Leaf` both sides are `0`. -/
theorem size_delMin {t : BinaryTree α} (hbraun : braun t) :
    numNodes (delMin t) = numNodes t - 1 := by
  cases t with
  | nil => rfl
  | node c l r =>
      cases l with
      | nil =>
          obtain ⟨hsize, _, _⟩ := hbraun
          have hr0 : numNodes r = 0 := by
            simp only [numNodes] at hsize
            rcases hsize with hs | hs <;> omega
          have hr : r = Leaf := by
            cases r with
            | nil => rfl
            | node y l' r' => simp [numNodes] at hr0
          subst hr
          rfl
      | node x₁ l₁ r₁ =>
          cases hdl : delLeft (Node l₁ x₁ r₁) with
          | none =>
              obtain ⟨y, l', hdl'⟩ := delLeft_some_of_ne_leaf
                (show (Node l₁ x₁ r₁ : BinaryTree α) ≠ Leaf by simp)
              rw [hdl'] at hdl; contradiction
          | some p =>
              obtain ⟨y, l'⟩ := p
              have hdl' : delLeft (Node l₁ x₁ r₁) = some (y, l') := hdl
              have hs : braun (Node r y l') := braun_siftDown_arg hbraun hdl'
              have hsd : delMin (Node (Node l₁ x₁ r₁) c r)
                  = siftDown r y l' := by simp [delMin, hdl]
              rw [hsd, size_siftDown hs]
              have h1 : numNodes (Node (Node l₁ x₁ r₁) c r)
                  = numNodes (Node l₁ x₁ r₁) + numNodes r + 1 := rfl
              have hsz : numNodes (Node l₁ x₁ r₁) = numNodes l' + 1 := delLeft_size hdl'
              simp only [Node] at h1 hsz ⊢
              omega



/-! ### Running-time functions -/

/-- Step-counting version of `insert`: 1 on `Leaf`; on a node, 1 plus
    the step count of the recursive insertion into the right child. -/
def T_insert (a : α) : BinaryTree α → ℕ
  | nil => 1
  | node x _ r => (if a < x then T_insert x r else T_insert a r) + 1

/-- Step-counting version of `delLeft`: 0 on `Leaf`, 1 on a node with a
    `Leaf` left child, and 1 plus the step count of the recursive call
    otherwise. -/
def T_delLeft : BinaryTree α → ℕ
  | nil => 0
  | node _ Leaf _ => 1
  | Node (Node l₁ x₁ r₁) _ _ => T_delLeft (Node l₁ x₁ r₁) + 1

/-- Charge 1 in each terminal equation, including a swap with a
    singleton left child. In a recursive equation charge 1 plus the cost
    of the chosen child call. -/
def T_siftDown : BinaryTree α → α → BinaryTree α → ℕ
  | Leaf, _, _ => 1
  | Node Leaf _ _, _, Leaf => 1
  | Node (Node l₁ x₁ r₁) x₂ r₂, a, Leaf =>
      if a ≤ x₂ then 1 else T_siftDown (Node l₁ x₁ r₁) a r₂ + 1
  | Node l₁ x₁ r₁, a, Node l₂ x₂ r₂ =>
      if a ≤ x₁ ∧ a ≤ x₂ then 1
      else if x₁ ≤ x₂ then T_siftDown l₁ a r₁ + 1
      else T_siftDown l₂ a r₂ + 1
termination_by l _ r => numNodes l + numNodes r
decreasing_by
  all_goals simp only [numNodes]
  all_goals omega

/-- Step-counting version of `delMin`: 0 on `Leaf` and on a node with
    a `Leaf` left child; otherwise `T_delLeft` of the left child plus
    `T_siftDown` of the sift-down step (or 0 when `delLeft` returns
    `none`). -/
def T_delMin : BinaryTree α → ℕ
  | nil => 0
  | node _ Leaf _ => 0
  | Node (Node l₁ x₁ r₁) _ r =>
      T_delLeft (Node l₁ x₁ r₁) +
        (match delLeft (Node l₁ x₁ r₁) with
         | some (y, l') => T_siftDown r y l'
         | none => 0)

/-- The defining equation of `T_delMin` on a node whose left child is
    non-empty: `T_delMin (Node l x r) = T_delLeft l + (match delLeft l
    with some (y, l') => T_siftDown r y l' | none => 0)` when
    `l ≠ Leaf`. (For `l = Leaf`, `T_delMin (Node Leaf x r) = 0` by
    definition.) -/
theorem T_delMin_eq {l : BinaryTree α} {x : α} {r : BinaryTree α} (hl : l ≠ Leaf) :
    T_delMin (Node l x r) = T_delLeft l +
      (match delLeft l with
       | some (y, l') => T_siftDown r y l'
       | none => 0) := by
  cases l with
  | nil => exact absurd rfl hl
  | node x₁ l₁ r₁ => rfl

/-- `T_insert a t ≤ height t + 1`: inserting costs at most the height plus one recursive-call
    step, for every `a` and `t`, with no invariant hypothesis. -/
theorem T_insert_le (a : α) (t : BinaryTree α) : T_insert a t ≤ height t + 1 := by
  induction t generalizing a with
  | nil => rfl
  | node x l r ihl ihr =>
      simp only [T_insert, height]
      split_ifs with h
      · have h1 : T_insert x r ≤ height r + 1 := ihr x
        omega
      · have h1 : T_insert a r ≤ height r + 1 := ihr a
        omega

omit [LinearOrder α] in
/-- `T_delLeft t ≤ height t` for every non-empty `t` (the `t ≠ Leaf` hypothesis is the only one;
    no `braun` / `CartesianTree.HeapOrdered` hypothesis). -/
theorem T_delLeft_le {t : BinaryTree α} (ht : t ≠ Leaf) :
    T_delLeft t ≤ height t := by
  induction t with
  | nil => exact absurd rfl ht
  | node c l r ih =>
      cases l with
      | nil => simp [T_delLeft, height]
      | node x₁ l₁ r₁ =>
          have h1 : T_delLeft (Node l₁ x₁ r₁)
              ≤ height (Node l₁ x₁ r₁) :=
            ih (by simp)
          have hT : T_delLeft (Node (Node l₁ x₁ r₁) c r)
              = T_delLeft (Node l₁ x₁ r₁) + 1 := rfl
          have hH : height (Node (Node l₁ x₁ r₁) c r)
              = max (height (Node l₁ x₁ r₁)) (height r) + 1 := rfl
          rw [hT, hH]
          exact le_trans (Nat.add_le_add_right h1 1)
            (Nat.add_le_add_right (le_max_left _ _) 1)

/-- `T_siftDown l a r ≤ max (height l) (height r) + 1` when `Node l a r` is `braun`. -/
theorem T_siftDown_le {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (hbraun : braun (Node l a r)) :
    T_siftDown l a r ≤ max (height l) (height r) + 1 := by
  induction l, a, r using T_siftDown.induct with
  | case1 a x =>
      rw [braun_node] at hbraun
      have hsize0 : numNodes x = 0 := by
        have hb := hbraun.1
        simp only [numNodes] at hb
        omega
      have hx : x = Leaf := by
        cases x with
        | nil => rfl
        | node y l' r' => simp [numNodes] at hsize0
      subst hx
      simp [T_siftDown, height]
  | case2 x a a1 =>
      -- `l = Node Leaf x a`, `r = Leaf`, element `a1` (names in this
      -- induction case: `x` root, `a` right subtree, `a1` element).
      rw [braun_node] at hbraun
      have hsize0 : numNodes a = 0 := by
        have hb := hbraun.1
        simp only [numNodes] at hb
        omega
      have ha : a = Leaf := by
        cases a with
        | nil => rfl
        | node y l' r' => simp [numNodes] at hsize0
      subst ha
      simp [T_siftDown, height]
  | case3 x₂ x₁ l₁ r₁ r₂ a hle =>
      rw [braun_node] at hbraun
      exfalso
      have hb := hbraun.1
      simp only [numNodes] at hb
      omega
  | case4 x₂ x₁ l₁ r₁ r₂ a hle ih =>
      rw [braun_node] at hbraun
      exfalso
      have hb := hbraun.1
      simp only [numNodes] at hb
      omega
  | case5 x₁ l₁ r₁ a x₂ l₂ r₂ hle =>
      simp [T_siftDown, hle, height]
  | case6 x₁ l₁ r₁ a x₂ l₂ r₂ hle h12 ih =>
      obtain ⟨hsize, hbl, hbr⟩ := hbraun
      have hb1 : braun (Node l₁ a r₁) := by
        rw [braun_node] at hbl
        rw [braun_node]
        exact ⟨hbl.1, hbl.2.1, hbl.2.2⟩
      have hih := ih hb1
      have hsd : T_siftDown (Node l₁ x₁ r₁) a (Node l₂ x₂ r₂)
          = T_siftDown l₁ a r₁ + 1 := by simp [T_siftDown, hle, h12]
      rw [hsd]
      have h1 : height (Node l₁ x₁ r₁) = max (height l₁) (height r₁) + 1 := rfl
      have hA : max (height l₁) (height r₁) + 1
          ≤ max (height (Node l₁ x₁ r₁)) (height (Node l₂ x₂ r₂)) := by
        rw [h1]; exact le_max_left _ _
      exact le_trans (Nat.add_le_add_right hih 1) (Nat.add_le_add_right hA 1)
  | case7 x₁ l₁ r₁ a x₂ l₂ r₂ hle h12 ih =>
      obtain ⟨hsize, hbl, hbr⟩ := hbraun
      have hb2 : braun (Node l₂ a r₂) := by
        rw [braun_node] at hbr
        rw [braun_node]
        exact ⟨hbr.1, hbr.2.1, hbr.2.2⟩
      have hih := ih hb2
      have hsd : T_siftDown (Node l₁ x₁ r₁) a (Node l₂ x₂ r₂)
          = T_siftDown l₂ a r₂ + 1 := by simp [T_siftDown, hle, h12]
      rw [hsd]
      have h2 : height (Node l₂ x₂ r₂) = max (height l₂) (height r₂) + 1 := rfl
      have hA : max (height l₂) (height r₂) + 1
          ≤ max (height (Node l₁ x₁ r₁)) (height (Node l₂ x₂ r₂)) := by
        rw [h2]; exact le_max_right _ _
      exact le_trans (Nat.add_le_add_right hih 1) (Nat.add_le_add_right hA 1)

/-- `T_delMin t ≤ 2 * height t` when `t` is `braun`: deleting the minimum
    costs at most twice the height in recursive-call steps. Combined
    with `braun_height_bound`, this gives a logarithmic bound on Braun
    trees. -/
theorem T_delMin_le {t : BinaryTree α} (hbraun : braun t) :
    T_delMin t ≤ 2 * height t := by
  cases t with
  | nil => rfl
  | node c l r =>
      cases l with
      | nil =>
          have hT : T_delMin (Node Leaf c r) = 0 := rfl
          rw [hT]; exact Nat.zero_le _
      | node x₁ l₁ r₁ =>
          cases hdl : delLeft (Node l₁ x₁ r₁) with
          | none =>
              obtain ⟨y, l', hdl'⟩ := delLeft_some_of_ne_leaf
                (show (Node l₁ x₁ r₁ : BinaryTree α) ≠ Leaf by simp)
              rw [hdl'] at hdl; contradiction
          | some p =>
              obtain ⟨y, l'⟩ := p
              have hdl' : delLeft (Node l₁ x₁ r₁) = some (y, l') := hdl
              have hs : braun (Node r y l') := braun_siftDown_arg hbraun hdl'
              have hT : T_delMin (Node (Node l₁ x₁ r₁) c r)
                  = T_delLeft (Node l₁ x₁ r₁) + T_siftDown r y l' := by
                simp [T_delMin, hdl]
              rw [hT]
              have h1 : T_delLeft (Node l₁ x₁ r₁)
                  ≤ height (Node l₁ x₁ r₁) :=
                T_delLeft_le (by simp)
              have h2 : T_siftDown r y l' ≤ max (height r) (height l') + 1 :=
                T_siftDown_le hs
              have h3 : height l' ≤ height (Node l₁ x₁ r₁) :=
                delLeft_height hdl'
              have h4 : height (Node (Node l₁ x₁ r₁) c r)
                  = max (height (Node l₁ x₁ r₁)) (height r) + 1 := rfl
              have hle : height (Node l₁ x₁ r₁)
                  ≤ max (height (Node l₁ x₁ r₁)) (height r) :=
                le_max_left _ _
              have hmax2 : max (height r) (height l')
                  ≤ max (height (Node l₁ x₁ r₁)) (height r) :=
                le_trans (max_le_max le_rfl h3) (le_of_eq (max_comm _ _))
              simp only [Node] at h1 h2 h3 h4 hle hmax2 ⊢
              omega



/-! ### The ADT discharge: Braun trees *are* priority queues -/

/-- The priority-queue ADT laws, discharged for Braun trees: the empty
    tree has empty multiset and satisfies `braun` and `CartesianTree.HeapOrdered`;
    insertion adds one occurrence and preserves `braun` / `CartesianTree.HeapOrdered`;
    deletion on a `braun` heap node removes the root occurrence and
    preserves `braun` / `CartesianTree.HeapOrdered`; on a non-empty `braun` heap, `SplayTree.root?`
    is the minimum of the multiset; the root of a heap node is `≤`
    every element of the tree; and `isEmpty t = true ↔
    msetTree t = 0`. -/
theorem pq_spec :
    msetTree (Leaf : BinaryTree α) = 0 ∧
    (braun (Leaf : BinaryTree α) ∧ CartesianTree.HeapOrdered (Leaf : BinaryTree α)) ∧
    (∀ (a : α) (t : BinaryTree α), braun t ∧ CartesianTree.HeapOrdered t →
      msetTree (insert a t) = {a} + msetTree t ∧
      braun (insert a t) ∧ CartesianTree.HeapOrdered (insert a t)) ∧
    (∀ (l : BinaryTree α) (a : α) (r : BinaryTree α),
      braun (Node l a r) ∧ CartesianTree.HeapOrdered (Node l a r) →
      msetTree (delMin (Node l a r)) = msetTree (Node l a r) - {a} ∧
      braun (delMin (Node l a r)) ∧ CartesianTree.HeapOrdered (delMin (Node l a r))) ∧
    (∀ (t : BinaryTree α), braun t ∧ CartesianTree.HeapOrdered t → msetTree t ≠ 0 →
      SplayTree.root? t = Min_mset (msetTree t)) ∧
    (∀ (l : BinaryTree α) (a : α) (r : BinaryTree α), CartesianTree.HeapOrdered (Node l a r) →
      ∀ y ∈ msetTree (Node l a r), a ≤ y) ∧
    (∀ (t : BinaryTree α), isEmpty t = true ↔ msetTree t = 0) := by
  refine ⟨rfl, ⟨trivial, trivial⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a t h
    exact ⟨mset_insert a t, braun_insert a h.1, heap_insert a h.2⟩
  · intro l a r h
    exact ⟨mset_delMin h.1 l a r rfl, braun_delMin h.1,
      heap_delMin h.2 h.1⟩
  · intro t h hm
    exact root?_eq_Min_mset h.2 (by
      intro hleaf; subst hleaf; simp [msetTree] at hm)
  · intro l a r h y hy
    exact heap_root_le h y hy
  · intro t
    exact isEmpty_iff_mset_eq_zero t

end Cslib.Algorithms.Lean.BraunTree
