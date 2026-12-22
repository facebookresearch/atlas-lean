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
  cases l with
  | nil => rfl
  | node x₁ l₁ r₁ =>
      cases l₁ with
      | nil =>
          cases r with
          | nil => rfl
          | node x₂ l₂ r₂ => rfl
      | node x₁' l₁' r₁' =>
          cases r with
          | nil => rfl
          | node x₂ l₂ r₂ => rfl

/-- On a `braun` node, `replaceMin` equals `siftDown`: if
    `braun (Node l a r)` then `replaceMin x (Node l a r) = siftDown l x r`.
    The `braun` hypothesis discharges the gap cases of the induction. -/
theorem replaceMin_siftDown {l : BinaryTree α} {a : α} {r : BinaryTree α} {x : α}
    (h : braun (Node l a r)) :
    replaceMin x (Node l a r) = siftDown l x r := by
  induction l, x, r using siftDown.induct with
  | case1 x_elem r =>
      rw [braun_node] at h
      have hsize0 : numNodes r = 0 := by
        have hb := h.1
        simp only [numNodes] at hb
        omega
      have hr : r = Leaf := by
        cases r with
        | nil => rfl
        | node y l' r' => simp [numNodes] at hsize0
      subst hr
      simp [replaceMin, siftDown]
  | case2 x₀ a_sub x_elem hle =>
      rw [braun_node] at h
      have hsize0 : numNodes a_sub = 0 := by
        have hb := h.1
        simp only [numNodes] at hb
        omega
      have ha : a_sub = Leaf := by
        cases a_sub with
        | nil => rfl
        | node y l' r' => simp [numNodes] at hsize0
      subst ha
      simp [replaceMin, siftDown, hle]
  | case3 x₀ a_sub x_elem hle =>
      rw [braun_node] at h
      have hsize0 : numNodes a_sub = 0 := by
        have hb := h.1
        simp only [numNodes] at hb
        omega
      have ha : a_sub = Leaf := by
        cases a_sub with
        | nil => rfl
        | node y l' r' => simp [numNodes] at hsize0
      subst ha
      simp [replaceMin, siftDown, hle]
  | case4 x₂ x₁ l₁ r₁ r₂ a_elem hle =>
      rw [braun_node] at h
      exfalso
      have hb := h.1
      simp only [numNodes] at hb
      omega
  | case5 x₂ x₁ l₁ r₁ r₂ a_elem hle ih =>
      rw [braun_node] at h
      exfalso
      have hb := h.1
      simp only [numNodes] at hb
      omega
  | case6 x₁ l₁ r₁ a_elem x₂ l₂ r₂ hle =>
      -- `replaceMin` condition `x ≤ x₁ ∧ x ≤ x₂` holds, so both
      -- sides are `Node (Node l₁ x₁ r₁) a_elem (Node l₂ x₂ r₂)`.
      simp [replaceMin, siftDown, hle]
  | case7 x₁ l₁ r₁ a_elem x₂ l₂ r₂ hle h12 ih =>
      -- `replaceMin` takes the `else / x₁ ≤ x₂` branch, mirroring
      -- `siftDown`'s. The induction hypothesis is
      -- `replaceMin a_elem (Node l₁ a_elem r₁) = siftDown l₁ a_elem r₁`
      -- (with root `a_elem`); `replaceMin` ignores the root, so it
      -- also holds with root `x₁`.
      have hbraun1 : braun (Node l₁ a_elem r₁) := by
        obtain ⟨_, hbl, _⟩ := h
        rw [braun_node] at hbl
        rw [braun_node]
        exact ⟨hbl.1, hbl.2.1, hbl.2.2⟩
      have hih := ih hbraun1
      have hroot : replaceMin a_elem (Node l₁ x₁ r₁) =
          siftDown l₁ a_elem r₁ := by rw [replaceMin_root_irrel]; exact hih
      simp [replaceMin, siftDown, hle, h12, hroot]
  | case8 x₁ l₁ r₁ a_elem x₂ l₂ r₂ hle h12 ih =>
      have hbraun2 : braun (Node l₂ a_elem r₂) := by
        obtain ⟨_, _, hbr⟩ := h
        rw [braun_node] at hbr
        rw [braun_node]
        exact ⟨hbr.1, hbr.2.1, hbr.2.2⟩
      have hih := ih hbraun2
      have hroot : replaceMin a_elem (Node l₂ x₂ r₂) =
          siftDown l₂ a_elem r₂ := by rw [replaceMin_root_irrel]; exact hih
      simp [replaceMin, siftDown, hle, h12, hroot]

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


/-- The multiset of a heapMerge is the sum of the multisets of the arguments, when the arguments are
    the children of a `braun` node: if `braun (Node l a r)` then `msetTree (heapMerge l r) =
    msetTree l + msetTree r`. -/
theorem mset_merge {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (h : braun (Node l a r)) :
    msetTree (heapMerge l r) = msetTree l + msetTree r := by
  induction l, r using heapMerge.induct with
  | case1 r =>
      rw [braun_node] at h
      have hsize0 : numNodes r = 0 := by
        have hb := h.1
        simp only [numNodes] at hb
        omega
      have hr : r = Leaf := by
        cases r with
        | nil => rfl
        | node y l' r' => simp [numNodes] at hsize0
      subst hr
      simp [heapMerge, msetTree]
  | case2 a₁ l₁ r₁ =>
      simp [heapMerge, msetTree]
  | case3 a₁ l₁ r₁ a₂ l₂ r₂ hle ih =>
      have hbraun1 : braun (Node l₁ a r₁) := by
        obtain ⟨_, hbl, _⟩ := h
        exact braun_node_root_irrel.mp hbl
      have hih := ih hbraun1
      have hmerge : heapMerge (Node l₁ a₁ r₁) (Node l₂ a₂ r₂)
          = Node (Node l₂ a₂ r₂) a₁ (heapMerge l₁ r₁) := by
        simp [heapMerge, hle]
      rw [hmerge]
      have m1 : msetTree (Node (Node l₂ a₂ r₂) a₁ (heapMerge l₁ r₁))
          = {a₁} + msetTree (Node l₂ a₂ r₂) + msetTree (heapMerge l₁ r₁) := rfl
      have m2 : msetTree (Node l₁ a₁ r₁)
          = {a₁} + msetTree l₁ + msetTree r₁ := rfl
      have m3 : msetTree (Node l₂ a₂ r₂)
          = {a₂} + msetTree l₂ + msetTree r₂ := rfl
      rw [m1, hih, m2, m3]
      ac_rfl
  | case4 a₁ l₁ r₁ a₂ l₂ r₂ hle x l' hdl =>
      have hbraun2 : braun (Node l₂ a₂ r₂) := by
        obtain ⟨_, _, hbr⟩ := h
        exact hbr
      have hbraun2' : braun (Node l₂ x r₂) :=
        braun_node_root_irrel.mp hbraun2
      have hrep : replaceMin x (Node l₂ a₂ r₂) = siftDown l₂ x r₂ :=
        replaceMin_siftDown hbraun2
      have hmerge : heapMerge (Node l₁ a₁ r₁) (Node l₂ a₂ r₂)
          = Node (replaceMin x (Node l₂ a₂ r₂)) a₂ l' := by
        simp [heapMerge, hle, hdl]
      have hdelm : msetTree (Node l₁ a₁ r₁) = {x} + msetTree l' :=
        delLeft_mset hdl
      have m1 : msetTree (Node (siftDown l₂ x r₂) a₂ l')
          = {a₂} + msetTree (siftDown l₂ x r₂) + msetTree l' := rfl
      rw [hmerge, hrep, m1, mset_siftDown hbraun2']
      have m2 : msetTree (Node l₁ a₁ r₁)
          = {a₁} + msetTree l₁ + msetTree r₁ := rfl
      have m3 : msetTree (Node l₂ a₂ r₂)
          = {a₂} + msetTree l₂ + msetTree r₂ := rfl
      rw [hdelm, m3]
      ac_rfl
  | case5 a₁ l₁ r₁ a₂ l₂ r₂ hle hdl =>
      obtain ⟨y, l'', hdl'⟩ := delLeft_some_of_ne_leaf
        (show (Node l₁ a₁ r₁ : BinaryTree α) ≠ Leaf by simp)
      rw [hdl'] at hdl
      contradiction

/-- Merging the children of a `braun` node yields a heap: if
    `braun (Node l a r)`, `CartesianTree.HeapOrdered l` and
    `CartesianTree.HeapOrdered r`, then
    `CartesianTree.HeapOrdered (heapMerge l r)`. The `braun` parent
    hypothesis is essential (see the module summary). -/
theorem heap_merge {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (hbraun : braun (Node l a r)) (hl : CartesianTree.HeapOrdered l)
    (hr : CartesianTree.HeapOrdered r) :
    CartesianTree.HeapOrdered (heapMerge l r) := by
  induction l, r using heapMerge.induct with
  | case1 r =>
      rw [braun_node] at hbraun
      have hsize0 : numNodes r = 0 := by
        have hb := hbraun.1
        simp only [numNodes] at hb
        omega
      have hr0 : r = Leaf := by
        cases r with
        | nil => rfl
        | node y l' r' => simp [numNodes] at hsize0
      subst hr0
      exact hr
  | case2 a₁ l₁ r₁ =>
      exact hl
  | case3 a₁ l₁ r₁ a₂ l₂ r₂ hle ih =>
      have hbraun1 : braun (Node l₁ a r₁) := by
        obtain ⟨_, hbl, _⟩ := hbraun
        exact braun_node_root_irrel.mp hbl
      have hhl : CartesianTree.HeapOrdered (Node l₁ a₁ r₁) := hl
      rw [heap_node] at hhl
      obtain ⟨_, _, hhl1, hhr1⟩ := hhl
      have hih : CartesianTree.HeapOrdered (heapMerge l₁ r₁) := ih hbraun1 hhl1 hhr1
      have hmerge : heapMerge (Node l₁ a₁ r₁) (Node l₂ a₂ r₂)
          = Node (Node l₂ a₂ r₂) a₁ (heapMerge l₁ r₁) := by
        simp [heapMerge, hle]
      rw [hmerge, heap_node]
      refine ⟨?_, ?_, hr, hih⟩
      · intro y hy
        exact le_trans hle (heap_root_le hr y hy)
      · intro y hy
        have hmem : y ∈ msetTree l₁ + msetTree r₁ := by
          have hm : msetTree (heapMerge l₁ r₁) = msetTree l₁ + msetTree r₁ :=
            mset_merge hbraun1
          rw [← hm]
          exact hy
        simp only [Multiset.mem_add] at hmem
        rcases hmem with hy1 | hy1
        · exact heap_root_le hl y (by
            rw [show msetTree (Node l₁ a₁ r₁) = {a₁} + msetTree l₁ + msetTree r₁ from rfl]
            exact (Multiset.mem_add).mpr (Or.inl ((Multiset.mem_add).mpr (Or.inr hy1))))
        · exact heap_root_le hl y (by
            rw [show msetTree (Node l₁ a₁ r₁) = {a₁} + msetTree l₁ + msetTree r₁ from rfl]
            exact (Multiset.mem_add).mpr (Or.inr hy1))
  | case4 a₁ l₁ r₁ a₂ l₂ r₂ hle x l' hdl =>
      have hbraun2 : braun (Node l₂ a₂ r₂) := by
        obtain ⟨_, _, hbr⟩ := hbraun
        exact hbr
      have hbraun2' : braun (Node l₂ x r₂) :=
        braun_node_root_irrel.mp hbraun2
      have hrep : replaceMin x (Node l₂ a₂ r₂) = siftDown l₂ x r₂ :=
        replaceMin_siftDown hbraun2
      have hmerge : heapMerge (Node l₁ a₁ r₁) (Node l₂ a₂ r₂)
          = Node (replaceMin x (Node l₂ a₂ r₂)) a₂ l' := by
        simp [heapMerge, hle, hdl]
      rw [hmerge]
      have hhl : CartesianTree.HeapOrdered (Node l₁ a₁ r₁) := hl
      rw [heap_node] at hhl
      obtain ⟨_, _, hhl1, hhr1⟩ := hhl
      have hhr : CartesianTree.HeapOrdered (Node l₂ a₂ r₂) := hr
      rw [heap_node] at hhr
      obtain ⟨_, _, hhr1, hhr2⟩ := hhr
      have hrep_heap : CartesianTree.HeapOrdered (replaceMin x (Node l₂ a₂ r₂)) := by
        rw [hrep]
        exact heap_siftDown hbraun2' hhr1 hhr2
      have hl'_heap : CartesianTree.HeapOrdered l' := delLeft_heap hdl hl
      have hx : a₂ ≤ x := by
        have hmem : x ∈ msetTree (Node l₁ a₁ r₁) := by
          rw [delLeft_mset hdl]
          exact (Multiset.mem_add).mpr (Or.inl (Multiset.mem_singleton.mpr rfl))
        have ha1x : a₁ ≤ x := heap_root_le hl x hmem
        exact le_trans (le_of_lt (lt_of_not_ge hle)) ha1x
      rw [heap_node]
      refine ⟨?_, ?_, hrep_heap, hl'_heap⟩
      · intro y hy
        rw [hrep, mset_siftDown hbraun2'] at hy
        simp only [Multiset.mem_add, Multiset.mem_singleton] at hy
        rcases hy with rfl | (hy | hy)
        · exact hx
        · exact heap_root_le hr y (by
            rw [show msetTree (Node l₂ a₂ r₂) = {a₂} + msetTree l₂ + msetTree r₂ from rfl]
            exact (Multiset.mem_add).mpr (Or.inl ((Multiset.mem_add).mpr (Or.inr hy))))
        · exact heap_root_le hr y (by
            rw [show msetTree (Node l₂ a₂ r₂) = {a₂} + msetTree l₂ + msetTree r₂ from rfl]
            exact (Multiset.mem_add).mpr (Or.inr hy))
      · intro y hy
        have hy_in : y ∈ msetTree (Node l₁ a₁ r₁) := by
          rw [delLeft_mset hdl]
          exact (Multiset.mem_add).mpr (Or.inr hy)
        exact le_trans (le_of_lt (lt_of_not_ge hle)) (heap_root_le hl y hy_in)
  | case5 a₁ l₁ r₁ a₂ l₂ r₂ hle hdl =>
      obtain ⟨y, l'', hdl'⟩ := delLeft_some_of_ne_leaf
        (show (Node l₁ a₁ r₁ : BinaryTree α) ≠ Leaf by simp)
      rw [hdl'] at hdl
      contradiction

/-- The heapMerge of a `braun` node's children is `braun`, with numNodes the sum of the sizes:
    if `braun (Node l a r)` then `braun (heapMerge l r)` and
    `numNodes (heapMerge l r) = numNodes l + numNodes r`. -/
theorem braun_size_merge {l : BinaryTree α} {a : α} {r : BinaryTree α}
    (h : braun (Node l a r)) :
    braun (heapMerge l r) ∧ numNodes (heapMerge l r) = numNodes l + numNodes r := by
  induction l, r using heapMerge.induct with
  | case1 r =>
      rw [braun_node] at h
      have hsize0 : numNodes r = 0 := by
        have hb := h.1
        simp only [numNodes] at hb
        omega
      have hr : r = Leaf := by
        cases r with
        | nil => rfl
        | node y l' r' => simp [numNodes] at hsize0
      subst hr
      exact ⟨trivial, by simp [heapMerge, numNodes]⟩
  | case2 a₁ l₁ r₁ =>
      obtain ⟨_, hbl, _⟩ := h
      exact ⟨hbl, by simp [heapMerge, numNodes]⟩
  | case3 a₁ l₁ r₁ a₂ l₂ r₂ hle ih =>
      obtain ⟨hsize, hbl, hbr⟩ := h
      have hbraun1 : braun (Node l₁ a r₁) := braun_node_root_irrel.mp hbl
      obtain ⟨ihbraun, ihsize⟩ := ih hbraun1
      have hmerge : heapMerge (Node l₁ a₁ r₁) (Node l₂ a₂ r₂)
          = Node (Node l₂ a₂ r₂) a₁ (heapMerge l₁ r₁) := by
        simp [heapMerge, hle]
      rw [hmerge]
      constructor
      · rw [braun_node]
        refine ⟨?_, hbr, ihbraun⟩
        have h1 : numNodes (Node l₂ a₂ r₂) = numNodes l₂ + numNodes r₂ + 1 := rfl
        have h2 : numNodes (heapMerge l₁ r₁) = numNodes l₁ + numNodes r₁ := ihsize
        have h3 : numNodes (Node l₁ a₁ r₁) = numNodes l₁ + numNodes r₁ + 1 := rfl
        have h4 : numNodes (Node l₂ a₂ r₂) = numNodes l₂ + numNodes r₂ + 1 := rfl
        simp only [Node] at h1 h2 h3 h4 ⊢
        rcases hsize with hs | hs <;> omega
      · have h1 : numNodes (Node (Node l₂ a₂ r₂) a₁ (heapMerge l₁ r₁))
            = numNodes (Node l₂ a₂ r₂) + numNodes (heapMerge l₁ r₁) + 1 := rfl
        have h2 : numNodes (Node l₂ a₂ r₂) = numNodes l₂ + numNodes r₂ + 1 := rfl
        have h3 : numNodes (Node l₁ a₁ r₁) = numNodes l₁ + numNodes r₁ + 1 := rfl
        simp only [Node] at h1 h2 h3 ⊢
        omega
  | case4 a₁ l₁ r₁ a₂ l₂ r₂ hle x l' hdl =>
      obtain ⟨hsize, hbl, hbr⟩ := h
      have hbraun2 : braun (Node l₂ a₂ r₂) := hbr
      have hbraun2' : braun (Node l₂ x r₂) :=
        braun_node_root_irrel.mp hbraun2
      have hrep : replaceMin x (Node l₂ a₂ r₂) = siftDown l₂ x r₂ :=
        replaceMin_siftDown hbraun2
      have hmerge : heapMerge (Node l₁ a₁ r₁) (Node l₂ a₂ r₂)
          = Node (replaceMin x (Node l₂ a₂ r₂)) a₂ l' := by
        simp [heapMerge, hle, hdl]
      rw [hmerge]
      constructor
      · rw [braun_node]
        refine ⟨?_, ?_, delLeft_braun hdl hbl⟩
        · have h1 : numNodes (replaceMin x (Node l₂ a₂ r₂))
              = numNodes l₂ + numNodes r₂ + 1 := by
            rw [hrep, size_siftDown hbraun2']
          have h2 : numNodes l' + 1 = numNodes (Node l₁ a₁ r₁) := by
            rw [← delLeft_size hdl]
          have h3 : numNodes (Node l₁ a₁ r₁) = numNodes l₁ + numNodes r₁ + 1 := rfl
          have h4 : numNodes (Node l₂ a₂ r₂) = numNodes l₂ + numNodes r₂ + 1 := rfl
          simp only [Node] at h1 h2 h3 h4 ⊢
          rcases hsize with hs | hs <;> omega
        · rw [hrep]
          exact braun_siftDown hbraun2'
      · have h1 : numNodes (Node (replaceMin x (Node l₂ a₂ r₂)) a₂ l')
            = numNodes (replaceMin x (Node l₂ a₂ r₂)) + numNodes l' + 1 := rfl
        have h2 : numNodes (replaceMin x (Node l₂ a₂ r₂))
            = numNodes l₂ + numNodes r₂ + 1 := by
          rw [hrep, size_siftDown hbraun2']
        have h3 : numNodes l' + 1 = numNodes (Node l₁ a₁ r₁) := by
          rw [← delLeft_size hdl]
        have h4 : numNodes (Node l₁ a₁ r₁) = numNodes l₁ + numNodes r₁ + 1 := rfl
        have h5 : numNodes (Node l₂ a₂ r₂) = numNodes l₂ + numNodes r₂ + 1 := rfl
        simp only [Node] at h1 h2 h3 h4 h5 ⊢
        omega
  | case5 a₁ l₁ r₁ a₂ l₂ r₂ hle hdl =>
      obtain ⟨y, l'', hdl'⟩ := delLeft_some_of_ne_leaf
        (show (Node l₁ a₁ r₁ : BinaryTree α) ≠ Leaf by simp)
      rw [hdl'] at hdl
      contradiction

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
  have hm : msetTree (heapMerge l r) = msetTree l + msetTree r := mset_merge hbraun
  have h1 : msetTree (Node l a r) = {a} + msetTree l + msetTree r := rfl
  change msetTree (heapMerge l r) = msetTree (Node l a r) - {a}
  rw [hm, h1]
  rw [show ({a} + msetTree l + msetTree r) = {a} + (msetTree l + msetTree r) from by ac_rfl]
  rw [add_tsub_cancel_left]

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
  refine ⟨rfl, ⟨trivial, trivial⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a t h
    exact ⟨mset_insert a t, braun_insert a h.1, heap_insert a h.2⟩
  · intro l a r h
    exact ⟨mset_delMin2 h.1, braun_delMin2 h.1, heap_delMin2 h.2 h.1⟩
  · intro t h hm
    exact root?_eq_Min_mset h.2 (by
      intro hleaf; subst hleaf; simp [msetTree] at hm)
  · intro l a r h y hy
    exact heap_root_le h y hy
  · intro t
    exact isEmpty_iff_mset_eq_zero t

end Cslib.Algorithms.Lean.BraunTree.ReplaceMin
