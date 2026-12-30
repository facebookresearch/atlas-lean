/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Priority_Queue_Braun/Priority_Queue_Braun2.thy` (Archive of Formal Proofs, entry
`Priority_Queue_Braun`, https://www.isa-afp.org/entries/Priority_Queue_Braun.html):
Copyright (c) Tobias Nipkow. All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Tobias Nipkow
-/

module

public import Mathlib.Data.Tree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.PriorityQueue
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring

/-!
# Priority queues via Braun trees, second implementation

An alternative deletion operation for Braun-tree priority queues: `replaceMin` replaces
the root by a new element and restores the heap invariant with
`siftDown`, and `delMin2` deletes the minimum by dropping the root of
a node and merging its two children (`delMin2 (Node l _ r) = heapMerge l
r`). `replaceMin` (on a Braun tree) is exactly `siftDown`
(`replaceMin_siftDown`). `delMin2` follows the variant verified by
Jean-Christophe Filliâtre with the Why3 system, as described in the
source theory.

`heapMerge` merges the two children of a `braun` node: it compares the
roots, keeps the smaller root as the new root, and merges the
remainder. The heapMerge theorems (`mset_merge`, `heap_merge`,
`braun_size_merge`) all require the `braun` parent hypothesis
`braun (Node l a r)` (and the heap hypotheses where they state them);
without it `heapMerge` need not yield a heap — merging the heaps `S 3`
and `Node Leaf 1 (S 2)` puts `3` above `2`. `heapMerge` drops no element
in the cases the theorems cover: merging the singleton heaps `1` and
`2` retains both values. It does not preserve `braun` for arbitrary
heaps, but it preserves it when the arguments are the children of a
single `braun` node (`braun_size_merge`), which is all `delMin2`
needs.

`delMin2` is correct (`braun_delMin2`, `heap_delMin2`,
`mset_delMin2`), and `pq_spec2` discharges the priority-queue ADT a second time.

## Totality

The `heapMerge` equations do not cover `(Leaf, Node …)`; this
development totalises it as `heapMerge Leaf r = r`. That totalisation is
reachable on arbitrary inputs, but not on the inputs the lemmas use:
the `braun` parent hypothesis forces `r = Leaf` when `l = Leaf`.
The `Node Leaf` case is totalised as
`replaceMin x (Node Leaf _ r) = Node Leaf x r`; the singleton case is
used (e.g. in `replaceMin_siftDown`), and only its use with a
non-`Leaf` right child is excluded by the `braun` parent hypothesis
(which forces `r = Leaf` when `l = Leaf`). Note
Sorting's `mergeHeaps` (in `BraunTree.Sorting`) is a *different* function
(classic heap merge); the merges in this development have distinct
names (`flexMerge`, `heapMerge`, `mergeHeaps`).

Reference: T. Nipkow (ed.), *Functional Data Structures and Algorithms*
(ACM Books, 2025; text version of July 27, 2026), Chapter 16.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean.BraunTree.ReplaceMin

open BraunTree
open BinaryTree





variable {α : Type u} [LinearOrder α]

omit [LinearOrder α] in
/-- Root-irrelevance of `braun`: `braun (Node l a r)` does not mention
    the root `a`, so it is the same for any root. Used to feed
    induction hypotheses whose root differs from the goal's. -/
theorem braun_node_root_irrel {l r : BinaryTree α} {a b : α} :
    braun (Node l a r) ↔ braun (Node l b r) :=
  Iff.rfl

omit [LinearOrder α] in
/-- A Braun node with an empty left child has an empty right child. -/
private theorem eq_leaf_of_braun {a : α} {r : BinaryTree α} (h : braun (Node Leaf a r)) :
    r = Leaf :=
  numNodes_eq_zero_iff.mp (by have := h.1; simp only [numNodes] at this; omega)

/-- Replace the root of a tree by `x` and
    sift `x` down. The original root is discarded (hence `_` in the
    patterns). -/
def replaceMin (x : α) : BinaryTree α → BinaryTree α
  | nil => Leaf
  | node _ Leaf r => Node Leaf x r
  | Node (Node l₁ x₁ r₁) _ Leaf =>
      if x ≤ x₁ then Node (Node l₁ x₁ r₁) x Leaf
      else Node (replaceMin x (Node l₁ x₁ r₁)) x₁ Leaf
  | Node (Node l₁ x₁ r₁) _ (Node l₂ x₂ r₂) =>
      if x ≤ x₁ && x ≤ x₂ then
        Node (Node l₁ x₁ r₁) x (Node l₂ x₂ r₂)
      else if x₁ ≤ x₂ then
        Node (replaceMin x (Node l₁ x₁ r₁)) x₁ (Node l₂ x₂ r₂)
      else
        Node (Node l₁ x₁ r₁) x₂ (replaceMin x (Node l₂ x₂ r₂))

/-- `replaceMin` ignores the original root: the patterns only
    match on the shapes of `l` and `r`. Proved by casing on those
    shapes; in each shape both sides have the same equation. -/
theorem replaceMin_root_irrel {x : α} {l r : BinaryTree α} {a b : α} :
    replaceMin x (Node l a r) = replaceMin x (Node l b r) := by
  rcases l with _ | ⟨_, _ | _, _⟩ <;> cases r <;> rfl

/-- On a `braun` node, `replaceMin` equals `siftDown`: if
    `braun (Node l a r)` then `replaceMin x (Node l a r) = siftDown l x r`.
    The `braun` hypothesis discharges the gap cases of the induction. -/
theorem replaceMin_siftDown {l : BinaryTree α} {a : α} {r : BinaryTree α} {x : α}
    (h : braun (Node l a r)) :
    replaceMin x (Node l a r) = siftDown l x r := by
  induction l, x, r using siftDown.induct with
  | case1 =>
      obtain rfl := eq_leaf_of_braun h
      simp [replaceMin, siftDown]
  | case2 _ _ _ hle | case3 _ _ _ hle =>
      obtain rfl := eq_leaf_of_braun h.2.1
      simp [replaceMin, siftDown, hle]
  | case4 | case5 =>
      have hsize := h.1
      simp only [numNodes] at hsize
      omega
  | case6 _ _ _ _ _ _ _ hle => simp [replaceMin, siftDown, hle]
  -- In the last two cases `replaceMin` ignores the root of the child it recurses into, so the
  -- induction hypothesis applies to that child.
  | case7 x₁ _ _ _ _ _ _ hle h12 ih =>
      simp [replaceMin, siftDown, hle, h12, ← ih h.2.1, replaceMin_root_irrel (a := x₁) (b := a)]
  | case8 _ _ _ _ x₂ _ _ hle h12 ih =>
      simp [replaceMin, siftDown, hle, h12, ← ih h.2.2, replaceMin_root_irrel (a := x₂) (b := a)]

/-- `heapMerge`, the heap merge used by `delMin2`. It is correct only for the children of a `braun`
    node; see `mset_merge`, `heap_merge`, and `braun_size_merge` for the hypotheses. -/
def heapMerge : BinaryTree α → BinaryTree α → BinaryTree α
  | Leaf, r => r
  | Node l₁ a₁ r₁, Leaf => Node l₁ a₁ r₁
  | Node l₁ a₁ r₁, Node l₂ a₂ r₂ =>
      if a₁ ≤ a₂ then Node (Node l₂ a₂ r₂) a₁ (heapMerge l₁ r₁)
      else match delLeft (Node l₁ a₁ r₁) with
           | some (x, l') => Node (replaceMin x (Node l₂ a₂ r₂)) a₂ l'
           | none => Node l₁ a₁ r₁

/-- Delete the minimum by dropping the root of a node and merging its two children: `delMin2
    (Node l _ r) = heapMerge l r` (and `delMin2 Leaf = Leaf`). -/
def delMin2 : BinaryTree α → BinaryTree α
  | nil => Leaf
  | node _ l r => heapMerge l r


/-- Combined specification of `heapMerge` on the children of a `braun` node: it keeps the multiset
    and the number of nodes, and preserves `braun` and `CartesianTree.HeapOrdered`. -/
private theorem heapMerge_spec {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (h : braun (Node l a r)) :
    msetTree (heapMerge l r) = msetTree l + msetTree r ∧
    numNodes (heapMerge l r) = numNodes l + numNodes r ∧ braun (heapMerge l r) ∧
    (CartesianTree.HeapOrdered l → CartesianTree.HeapOrdered r →
      CartesianTree.HeapOrdered (heapMerge l r)) := by
  fun_induction heapMerge l r with
  | case1 =>
      obtain rfl := eq_leaf_of_braun h
      exact ⟨rfl, rfl, trivial, fun _ hr => hr⟩
  | case2 => exact ⟨by simp [msetTree], by simp, h.2.1, fun hl _ => hl⟩
  | case3 a₁ l₁ r₁ a₂ l₂ r₂ hle ih =>
      obtain ⟨hsize, hbl, hbr⟩ := h
      obtain ⟨ihmset, ihsize, ihbraun, ihheap⟩ := ih hbl
      simp only [numNodes] at hsize
      refine ⟨?_, by simp only [numNodes]; omega,
        ⟨by simp only [numNodes]; omega, hbr, ihbraun⟩, fun hl hr => ?_⟩
      · simp only [msetTree, ihmset]
        ac_rfl
      · have hhl := heap_node.mp hl
        refine heap_node.mpr ⟨fun y hy => hle.trans (heap_root_le hr y hy), fun y hy => ?_, hr,
          ihheap hhl.2.2.1 hhl.2.2.2⟩
        rw [ihmset, Multiset.mem_add] at hy
        exact hy.elim (hhl.1 y) (hhl.2.1 y)
  | case4 a₁ l₁ r₁ a₂ l₂ r₂ hle x l' hdl =>
      obtain ⟨hsize, hbl, hbr⟩ := h
      have hmset := delLeft_mset hdl
      have hsize' := delLeft_size hdl
      have hx : braun (Node l₂ x r₂) := hbr
      rw [replaceMin_siftDown hbr]
      simp only [numNodes] at hsize hsize'
      refine ⟨?_, by simp only [numNodes, size_siftDown hx]; omega,
        ⟨by rw [size_siftDown hx]; omega, braun_siftDown hx, delLeft_braun hdl hbl⟩,
        fun hl hr => ?_⟩
      · rw [hmset]
        simp only [msetTree, mset_siftDown hx]
        ac_rfl
      · have hle' : ∀ y ∈ msetTree (Node l₁ a₁ r₁), a₂ ≤ y := fun y hy =>
          (le_of_not_ge hle).trans (heap_root_le hl y hy)
        have hhr := heap_node.mp hr
        rw [hmset] at hle'
        refine heap_node.mpr ⟨fun y hy => ?_, fun y hy => hle' y (by simp [hy]),
          heap_siftDown hx hhr.2.2.1 hhr.2.2.2, delLeft_heap hdl hl⟩
        simp only [mset_siftDown hx, Multiset.mem_add, Multiset.mem_singleton] at hy
        rcases hy with rfl | hy | hy
        exacts [hle' y (by simp), hhr.1 y hy, hhr.2.1 y hy]
  | case5 a₁ l₁ r₁ _ _ _ _ hdl =>
      obtain ⟨_, _, hdl'⟩ := delLeft_some_of_ne_leaf (t := Node l₁ a₁ r₁) (by simp)
      simp [hdl'] at hdl

/-- The multiset of a heapMerge is the sum of the multisets of the arguments, when the arguments are
    the children of a `braun` node: if `braun (Node l a r)` then `msetTree (heapMerge l r) =
    msetTree l + msetTree r`. -/
theorem mset_merge {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (h : braun (Node l a r)) :
    msetTree (heapMerge l r) = msetTree l + msetTree r :=
  (heapMerge_spec h).1

/-- Merging the children of a `braun` node yields a heap: if
    `braun (Node l a r)`, `CartesianTree.HeapOrdered l` and
    `CartesianTree.HeapOrdered r`, then
    `CartesianTree.HeapOrdered (heapMerge l r)`. The `braun` parent
    hypothesis is essential (see the module summary). -/
theorem heap_merge {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (hbraun : braun (Node l a r)) (hl : CartesianTree.HeapOrdered l)
    (hr : CartesianTree.HeapOrdered r) :
    CartesianTree.HeapOrdered (heapMerge l r) :=
  (heapMerge_spec hbraun).2.2.2 hl hr

/-- The heapMerge of a `braun` node's children is `braun`, with numNodes the sum of the sizes:
    if `braun (Node l a r)` then `braun (heapMerge l r)` and
    `numNodes (heapMerge l r) = numNodes l + numNodes r`. -/
theorem braun_size_merge {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (h : braun (Node l a r)) :
    braun (heapMerge l r) ∧ numNodes (heapMerge l r) = numNodes l + numNodes r :=
  ⟨(heapMerge_spec h).2.2.1, (heapMerge_spec h).2.1⟩

/-- Second deletion: `delMin2` preserves `braun` when `t` is `braun`. -/
theorem braun_delMin2 {t : BinaryTree α} (ht : braun t) : braun (delMin2 t) := by
  cases t with
  | nil => exact trivial
  | node c l r => exact (braun_size_merge ht).1

/-- Second deletion: `delMin2` preserves the heap invariant when
    `CartesianTree.HeapOrdered t` and `braun t`. -/
theorem heap_delMin2 {t : BinaryTree α} (hheap : CartesianTree.HeapOrdered t) (hbraun : braun t) :
    CartesianTree.HeapOrdered (delMin2 t) := by
  cases t with
  | nil => exact trivial
  | node c l r =>
      rw [heap_node] at hheap
      obtain ⟨_, _, hhl, hhr⟩ := hheap
      exact heap_merge hbraun hhl hhr

/-- Second deletion: `delMin2` removes the root, in `Node` form: if `Node l a r` is `braun` then
    `msetTree (delMin2 (Node l a r)) = msetTree (Node l a r) - {a}`. -/
theorem mset_delMin2 {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (hbraun : braun (Node l a r)) :
    msetTree (delMin2 (Node l a r)) =
      msetTree (Node l a r) - {a} := by
  simp only [delMin2, mset_merge hbraun, msetTree, add_assoc, add_tsub_cancel_left]

/-- The second priority-queue ADT laws, with `delMin` replaced by
    `delMin2`: the empty tree has empty multiset and satisfies `braun`
    and `CartesianTree.HeapOrdered`; insertion adds one occurrence and preserves `braun` /
    `CartesianTree.HeapOrdered`; deletion on a `braun` heap node removes the root occurrence
    and preserves `braun` / `CartesianTree.HeapOrdered`; on a non-empty `braun` heap,
    `SplayTree.root?` is the minimum of the multiset; the root of a heap node
    is `≤` every element; and `isEmpty t = true ↔ msetTree t = 0`. -/
theorem pq_spec2 :
    msetTree (Leaf : BinaryTree α) = 0 ∧
    (braun (Leaf : BinaryTree α) ∧ CartesianTree.HeapOrdered (Leaf : BinaryTree α)) ∧
    (∀ (a : α) (t : BinaryTree α), braun t ∧ CartesianTree.HeapOrdered t →
      msetTree (insert a t) = {a} + msetTree t ∧
      braun (insert a t) ∧ CartesianTree.HeapOrdered (insert a t)) ∧
    (∀ (l : BinaryTree α) (a : α) (r : BinaryTree α),
      braun (Node l a r) ∧ CartesianTree.HeapOrdered (Node l a r) →
      msetTree (delMin2 (Node l a r)) = msetTree (Node l a r) - {a} ∧
      braun (delMin2 (Node l a r)) ∧ CartesianTree.HeapOrdered (delMin2 (Node l a r))) ∧
    (∀ (t : BinaryTree α), braun t ∧ CartesianTree.HeapOrdered t → msetTree t ≠ 0 →
      SplayTree.root? t = Min_mset (msetTree t)) ∧
    (∀ (l : BinaryTree α) (a : α) (r : BinaryTree α), CartesianTree.HeapOrdered (Node l a r) →
      ∀ y ∈ msetTree (Node l a r), a ≤ y) ∧
    (∀ (t : BinaryTree α), isEmpty t = true ↔ msetTree t = 0) := by
  obtain ⟨hempty, hleaf, hinsert, -, hrest⟩ := pq_spec (α := α)
  exact ⟨hempty, hleaf, hinsert, fun l a r h =>
    ⟨mset_delMin2 h.1, braun_delMin2 h.1, heap_delMin2 h.2 h.1⟩, hrest⟩

end Cslib.Algorithms.Lean.BraunTree.ReplaceMin
