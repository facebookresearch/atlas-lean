/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Pairing_Heap/Pairing_Heap_Tree.thy` (Archive of Formal Proofs, entry `Pairing Heap`, https://isa-afp.org/entries/Pairing_Heap.html):
Copyright (c) 2016 Hauke Brinkop and Tobias Nipkow. All rights reserved.
Licensed under the BSD License.
Authors: Hauke Brinkop and Tobias Nipkow
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.PriorityQueueSpec
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Tree.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Tactic.ByCases
import Mathlib.Tactic.Cases

/-!
# Pairing heap with a binary-tree carrier

The carrier is Mathlib's `BinaryTree α`, with constructors `.nil`
and `.node x l r`; the label `x` precedes the left and right
subtrees. `numNodes` is the measure in the strong induction principle
`binaryTree_ind`. The operations treat the left subtree of a node as
its children and the right subtree as its following siblings.

`isRoot .nil` is `True`, and `isRoot (.node x l r)` is `r = .nil`.
`pheap .nil` is `True`; `pheap (.node x l r)` requires `x` to be at
most every element of `setTree l`, together with `pheap l` and
`pheap r`, and imposes no inequality between `x` and the elements
of `r`.

For linearly ordered labels, `link` combines the first two nodes on
a right spine when both are present, keeping the tail after those two
nodes as the right subtree of the result; it returns `.nil` and a
node with right subtree `.nil` unchanged. `pass1` applies itself to
the tail after the first two right-spine nodes before linking them,
with the same unchanged cases. `pass2` returns `.nil` on `.nil` and
otherwise recurses on the right subtree before linking. Deletion is
`delMin .nil = .nil` and `delMin (.node x hs r) = pass2 (pass1 hs)`,
discarding both `x` and `r`. `merge` returns the other tree when
either argument is `.nil`; on two nodes it discards both right
subtrees and is `link (.node x hsx (.node y hsy .nil))` for
`.node x hsx r1` and `.node y hsy r2`. `insert x hp` is
`merge (.node x .nil .nil) hp`, and `getMin` is `Option`-valued,
with `none` on `.nil` and `some x` on `.node x l r`.

This file proves structural descriptions of `link`, `pass1`, and
`pass2`; preservation of `isRoot` and of `pheap` under the hypotheses
stated for each theorem; membership for `getMin`, leastness under
`getMin t = some x`, `isRoot t`, and `pheap t`, and definedness when
`msetTree t ≠ 0`; and multiset equations for `link`, `pass1`, and
`pass2` for every tree, for `merge` of two roots, and for `delMin` of
a root whose `getMin` is `some x`. It also proves that the operations
satisfy `PriorityQueueMergeSpec` and `PriorityQueueSpec` with
invariant `fun t => isRoot t ∧ pheap t`. No amortized complexity
analysis is included.

References: H. Brinkop and T. Nipkow, "Pairing Heap", Archive of
Formal Proofs (2016, BSD), `thys/Pairing_Heap/Pairing_Heap_Tree.thy`
(https://isa-afp.org/entries/Pairing_Heap.html); T. Nipkow (ed.),
*Functional Data Structures and Algorithms: A Proof Assistant
Approach*, ACM Books, 2025, Chapter 4, §4.1, for `set_tree`, and
Chapter 23, §23.1 (pp. 257–264), for a textbook treatment of pairing
heaps. Names follow the terminology of the cited formalization where
that aids traceability.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace PairingHeap
namespace Tree

open BinaryTree

variable {α : Type u}

theorem numNodes_leaf : numNodes (BinaryTree.nil : BinaryTree α) = 0 := rfl

theorem numNodes_node (l r : BinaryTree α) (x : α) :
    numNodes (BinaryTree.node x l r) = numNodes l + numNodes r + 1 := rfl

/-- Strong induction on binary trees by `numNodes`: for a
predicate `P : BinaryTree α → Prop`, if
`∀ t, (∀ s, numNodes s < numNodes t → P s) → P t`, then `P u` for
every binary tree `u`. -/
theorem binaryTree_ind {P : BinaryTree α → Prop}
    (step : ∀ t : BinaryTree α, (∀ s : BinaryTree α, numNodes s < numNodes t → P s) → P t)
    (t : BinaryTree α) : P t := by
  exact (measure numNodes).wf.induction t step

/-- The set of labels of a binary tree, defined by
`setTree .nil = ∅` and
`setTree (.node x l r) = {x} ∪ setTree l ∪ setTree r`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms: A
Proof Assistant Approach*, ACM Books, 2025, Chapter 4, §4.1,
`set_tree`.) -/
def setTree : BinaryTree α → Set α
  | .nil => ∅
  | .node x l r => {x} ∪ setTree l ∪ setTree r

theorem setTree_leaf : setTree (BinaryTree.nil : BinaryTree α) = ∅ := by
  simp [setTree]

theorem setTree_node (l r : BinaryTree α) (x : α) :
    setTree (BinaryTree.node x l r) = {x} ∪ setTree l ∪ setTree r := by
  simp [setTree]

/-- The multiset of labels of a binary tree, defined by
`msetTree .nil = 0` and
`msetTree (.node x l r) = {x} + msetTree l + msetTree r`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms: A
Proof Assistant Approach*, ACM Books, 2025, `mset_tree`.) -/
def msetTree : BinaryTree α → Multiset α
  | .nil => 0
  | .node x l r => {x} + msetTree l + msetTree r

theorem msetTree_leaf : msetTree (BinaryTree.nil : BinaryTree α) = 0 := by
  simp [msetTree]

theorem msetTree_node (l r : BinaryTree α) (x : α) :
    msetTree (BinaryTree.node x l r) = {x} + msetTree l + msetTree r := by
  simp [msetTree]

/-- For every label `y` and binary tree `t`,
`y ∈ msetTree t ↔ y ∈ setTree t`. -/
theorem msetTree_mem {y : α} {t : BinaryTree α} :
    y ∈ msetTree t ↔ y ∈ setTree t := by
  induction t with
  | nil => simp [msetTree, setTree]
  | node x l r ihl ihr => simp [msetTree, setTree, ihl, ihr, or_assoc]

/-- For every binary tree `t`, `msetTree t = 0 ↔ t = .nil`. -/
theorem msetTree_eq_zero_iff (t : BinaryTree α) :
    msetTree t = 0 ↔ t = BinaryTree.nil := by
  cases t <;> simp [msetTree]

/-- The `Option`-valued root label of a binary tree, defined by
`getMin .nil = none` and `getMin (.node x l r) = some x` for every
`l` and `r`. (H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `get_min`; the `none` case is the
totalization here.) -/
def getMin : BinaryTree α → Option α
  | .nil => none
  | .node x _ _ => some x

theorem getMin_leaf : getMin (BinaryTree.nil : BinaryTree α) = none := rfl

theorem getMin_node (l r : BinaryTree α) (x : α) :
    getMin (BinaryTree.node x l r) = some x := rfl

/-- For a binary tree `t` and a label `x`, if
`getMin t = some x`, then `x ∈ msetTree t`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`.) -/
theorem getMin_mem (t : BinaryTree α) (x : α) (hx : getMin t = some x) :
    x ∈ msetTree t := by
  cases t <;> simp_all [getMin, msetTree]

/-- For a binary tree `t` and a label `x`, if
`getMin t = some x`, then `x ∈ setTree t`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `get_min_in`.) -/
theorem getMin_mem_set (t : BinaryTree α) (x : α) (hx : getMin t = some x) :
    x ∈ setTree t :=
  msetTree_mem.mp (getMin_mem t x hx)

/-- The root predicate: `isRoot .nil` is `True`, and
`isRoot (.node x l r)` is `r = .nil`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `is_root`.) -/
def isRoot : BinaryTree α → Prop
  | .nil => True
  | .node _ _ r => r = .nil

theorem isRoot_leaf : isRoot (BinaryTree.nil : BinaryTree α) ↔ True := Iff.rfl

theorem isRoot_node (l r : BinaryTree α) (x : α) :
    isRoot (BinaryTree.node x l r) ↔ r = .nil := Iff.rfl

/-- The emptiness predicate: `isEmpty t` is `t = .nil`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pairing: Priority_Queue_Merge`.) -/
def isEmpty : BinaryTree α → Prop := fun t => t = BinaryTree.nil

/-! ### Operations -/

/-- Linking the first two right-spine nodes for a linearly
ordered `α`, defined by
`link (.node x hsx (.node y hsy hs)) = if x < y then
.node x (.node y hsy hsx) hs else .node y (.node x hsx hsy) hs`.
The remaining cases, `.nil` and `.node x l .nil`, are returned
unchanged. (H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `link`.) -/
def link [LinearOrder α] : BinaryTree α → BinaryTree α
  | .node x hsx (.node y hsy hs) =>
    if x < y then .node x (.node y hsy hsx) hs else .node y (.node x hsx hsy) hs
  | t => t

theorem link_eq_pos [LinearOrder α] {hsx hsy hs : BinaryTree α} {x y : α} (h : x < y) :
    link (.node x hsx (.node y hsy hs)) =
      .node x (.node y hsy hsx) hs := by simp [link, h]

theorem link_eq_neg [LinearOrder α] {hsx hsy hs : BinaryTree α} {x y : α} (h : ¬ x < y) :
    link (.node x hsx (.node y hsy hs)) =
      .node y (.node x hsx hsy) hs := by simp [link, h]

theorem link_leaf [LinearOrder α] : link (BinaryTree.nil : BinaryTree α) = BinaryTree.nil := rfl

theorem link_node_leaf [LinearOrder α] (l : BinaryTree α) (x : α) :
    link (.node x l .nil) = .node x l .nil := rfl

/-- For all trees `hsx`, `hsy`, and `hs` and labels `x` and `y`
over a linearly ordered `α`,
`∃ l a, link (.node x hsx (.node y hsy hs)) = .node a l hs`. Here
`hs` is the tail after the first two right-spine nodes.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `link_struct`.) -/
theorem link_struct [LinearOrder α] {hsx hsy hs : BinaryTree α} {x y : α} :
    ∃ l a, link (.node x hsx (.node y hsy hs)) = .node a l hs := by
  by_cases hc : x < y
  · exact ⟨.node y hsy hsx, x, link_eq_pos hc⟩
  · exact ⟨.node x hsx hsy, y, link_eq_neg hc⟩

/-- The first right-spine pass for a linearly ordered `α`,
defined by
`pass1 (.node x hsx (.node y hsy hs)) =
link (.node x hsx (.node y hsy (pass1 hs)))`. The remaining cases,
`.nil` and `.node x l .nil`, are returned unchanged.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pass1`.) -/
def pass1 [LinearOrder α] : BinaryTree α → BinaryTree α
  | .node x hsx (.node y hsy hs) => link (.node x hsx (.node y hsy (pass1 hs)))
  | t => t

theorem pass1_leaf [LinearOrder α] : pass1 (BinaryTree.nil : BinaryTree α) = BinaryTree.nil := rfl

theorem pass1_node_leaf [LinearOrder α] (l : BinaryTree α) (x : α) :
    pass1 (.node x l .nil) = .node x l .nil := rfl

theorem pass1_cons2 [LinearOrder α] (hsx hsy hs : BinaryTree α) (x y : α) :
    pass1 (.node x hsx (.node y hsy hs)) =
      link (.node x hsx (.node y hsy (pass1 hs))) := rfl

/-- For all trees `hs1` and `hs` and a label `x` over a linearly
ordered `α`, `∃ l a r, pass1 (.node x hs1 hs) = .node a l r`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pass1_struct`.) -/
theorem pass1_struct [LinearOrder α] {hs1 : BinaryTree α} (x : α) (hs : BinaryTree α) :
    ∃ l a r, pass1 (.node x hs1 hs) = .node a l r := by
  cases hs with
  | nil => exact ⟨hs1, x, .nil, rfl⟩
  | node y hsy hs' =>
    obtain ⟨l, a, h⟩ := link_struct (hsx := hs1) (x := x) (hsy := hsy) (y := y) (hs := pass1 hs')
    exact ⟨l, a, pass1 hs', h⟩

/-- The second right-spine pass for a linearly ordered `α`,
defined by `pass2 .nil = .nil` and
`pass2 (.node x hsx hs) = link (.node x hsx (pass2 hs))`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pass2`.) -/
def pass2 [LinearOrder α] : BinaryTree α → BinaryTree α
  | .node x hsx hs => link (.node x hsx (pass2 hs))
  | .nil => .nil

theorem pass2_leaf [LinearOrder α] : pass2 (BinaryTree.nil : BinaryTree α) = BinaryTree.nil := rfl

theorem pass2_cons [LinearOrder α] (hsx hs : BinaryTree α) (x : α) :
    pass2 (.node x hsx hs) = link (.node x hsx (pass2 hs)) := rfl

/-- For all trees `hs1` and `hs` and a label `x` over a linearly
ordered `α`, `∃ l a, pass2 (.node x hs1 hs) = .node a l .nil`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pass2_struct`.) -/
theorem pass2_struct [LinearOrder α] {hs1 : BinaryTree α} (x : α) (hs : BinaryTree α) :
    ∃ l a, pass2 (.node x hs1 hs) = .node a l .nil := by
  induction hs generalizing hs1 x with
  | nil => exact ⟨hs1, x, rfl⟩
  | node y hsy hs' _ ih =>
    obtain ⟨l, a, h⟩ := ih (hs1 := hsy) y
    rw [pass2_cons, h]
    exact link_struct

/-- Deletion of the root for a linearly ordered `α`, defined by
`delMin .nil = .nil` and `delMin (.node x hs r) = pass2 (pass1 hs)`.
The node label `x` and the right subtree `r` are both discarded.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `del_min`.) -/
def delMin [LinearOrder α] : BinaryTree α → BinaryTree α
  | .nil => .nil
  | .node _ hs _ => pass2 (pass1 hs)

theorem delMin_leaf [LinearOrder α] : delMin (BinaryTree.nil : BinaryTree α) = BinaryTree.nil := rfl

theorem delMin_node [LinearOrder α] (hs : BinaryTree α) (x : α) (r : BinaryTree α) :
    delMin (.node x hs r) = pass2 (pass1 hs) := rfl

/-- Merge for a linearly ordered `α`, defined by
`merge .nil hp = hp`, `merge hp .nil = hp`, and
`merge (.node x hsx r1) (.node y hsy r2) =
link (.node x hsx (.node y hsy .nil))`. In the node-node case, both
right subtrees `r1` and `r2` are discarded.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `merge`.) -/
def merge [LinearOrder α] : BinaryTree α → BinaryTree α → BinaryTree α
  | .nil, hp => hp
  | hp, .nil => hp
  | .node x hsx _, .node y hsy _ => link (.node x hsx (.node y hsy .nil))

theorem merge_leaf_left [LinearOrder α] (hp : BinaryTree α) : merge .nil hp = hp := rfl

theorem merge_leaf_right [LinearOrder α] (hp : BinaryTree α) : merge hp .nil = hp := by
  cases hp <;> rfl

theorem merge_node_node [LinearOrder α] (hsx hsy : BinaryTree α) (x y : α) (r1 r2 : BinaryTree α) :
    merge (.node x hsx r1) (.node y hsy r2) =
      link (.node x hsx (.node y hsy .nil)) := rfl

/-- Insertion for a linearly ordered `α`, defined by
`insert x hp = merge (.node x .nil .nil) hp`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `insert`.) -/
def insert [LinearOrder α] (x : α) : BinaryTree α → BinaryTree α
  | hp => merge (.node x .nil .nil) hp

theorem insert_eq [LinearOrder α] (x : α) (hp : BinaryTree α) :
    insert x hp = merge (.node x .nil .nil) hp := rfl

/-- Heap order for a linearly ordered `α`: `pheap .nil` is
`True`, and `pheap (.node x l r)` is
`(∀ y ∈ setTree l, x ≤ y) ∧ pheap l ∧ pheap r`. It imposes no
inequality between `x` and the elements of `r`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pheap`.) -/
def pheap [LinearOrder α] : BinaryTree α → Prop
  | .nil => True
  | .node x l r => (∀ y ∈ setTree l, x ≤ y) ∧ pheap l ∧ pheap r

theorem pheap_leaf [LinearOrder α] : pheap (BinaryTree.nil : BinaryTree α) ↔ True := by
  simp [pheap]

theorem pheap_node [LinearOrder α] (l r : BinaryTree α) (x : α) :
    pheap (.node x l r) ↔ (∀ y ∈ setTree l, x ≤ y) ∧ pheap l ∧ pheap r := by
  simp [pheap]

/-- For trees `h1` and `h2` over a linearly ordered `α`, if
`isRoot h1` and `isRoot h2`, then `isRoot (merge h1 h2)`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `is_root_merge`.) -/
theorem isRoot_merge [LinearOrder α] {h1 h2 : BinaryTree α} (h1r : isRoot h1)
    (h2r : isRoot h2) : isRoot (merge h1 h2) := by
  cases h1 <;> cases h2 <;> grind [merge, link, isRoot]

/-- For a label `x` and any binary tree `h` over a linearly ordered `α`, `isRoot (insert x h)`.
Brinkop and Nipkow ("Pairing Heap", AFP 2016, `Pairing_Heap_Tree.thy`, `is_root_insert`) assume
`isRoot h`; the unconditional statement for arbitrary `h` is derived here. -/
theorem isRoot_insert [LinearOrder α] {x : α} {h : BinaryTree α} :
    isRoot (insert x h) := by
  cases h <;> grind [insert, merge, link, isRoot]

/-- For a tree `h` over a linearly ordered `α`, if `isRoot h`,
then `isRoot (delMin h)`. (H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `is_root_del_min`.) -/
theorem isRoot_delMin [LinearOrder α] {h : BinaryTree α} (hr : isRoot h) :
    isRoot (delMin h) := by
  cases h with
  | nil => trivial
  | node x hs rx =>
    obtain rfl := hr
    rw [delMin_node]
    cases pass1 hs with
    | nil => trivial
    | node y l r =>
      obtain ⟨l', a, h⟩ := pass2_struct (hs1 := l) y r
      rw [h]
      rfl

/-- For a tree `t` over a linearly ordered `α`, if `t ≠ .nil`
and `pheap t`, then `pheap (link t)`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pheap_link`.) -/
theorem pheap_link [LinearOrder α] {t : BinaryTree α} (hne : t ≠ .nil) (hp : pheap t) :
    pheap (link t) := by
  cases t with
  | nil => exact absurd rfl hne
  | node x hsx hs => cases hs <;> grind [link, pheap, setTree]

/-- For a tree `t` over a linearly ordered `α`, if `pheap t`,
then `pheap (pass1 t)`. (H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pheap_pass1`.) -/
theorem pheap_pass1 [LinearOrder α] {t : BinaryTree α} (hp : pheap t) :
    pheap (pass1 t) := by
  fun_induction pass1 t with
  | case1 x hsx y hsy hs ih =>
    obtain ⟨hx, hpx, hy, hpy, hps⟩ := hp
    exact pheap_link (by simp) ⟨hx, hpx, hy, hpy, ih hps⟩
  | case2 => exact hp

/-- For a tree `t` over a linearly ordered `α`, if `pheap t`,
then `pheap (pass2 t)`. (H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pheap_pass2`.) -/
theorem pheap_pass2 [LinearOrder α] {t : BinaryTree α} (hp : pheap t) :
    pheap (pass2 t) := by
  induction t with
  | nil => exact hp
  | node x l r _ ihr => exact pheap_link (by simp) ⟨hp.1, hp.2.1, ihr hp.2.2⟩

/-- For a tree `t` over a linearly ordered `α`, if `isRoot t`
and `pheap t`, then `pheap (delMin t)`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pheap_del_min`.) -/
theorem pheap_delMin [LinearOrder α] {t : BinaryTree α} (hr : isRoot t) (hp : pheap t) :
    pheap (delMin t) := by
  cases t with
  | nil => exact hp
  | node x hs rx =>
    obtain rfl := hr
    exact pheap_pass2 (pheap_pass1 hp.2.1)

/-- For trees `h1` and `h2` over a linearly ordered `α`, if
`isRoot h1`, `isRoot h2`, `pheap h1`, and `pheap h2`, then
`pheap (merge h1 h2)`. (H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pheap_merge`.) -/
theorem pheap_merge [LinearOrder α] {h1 h2 : BinaryTree α} (h1r : isRoot h1)
    (h2r : isRoot h2) (h1p : pheap h1) (h2p : pheap h2) :
    pheap (merge h1 h2) := by
  rcases h1 with _ | ⟨x, hsx, rx⟩
  · exact h2p
  rcases h2 with _ | ⟨y, hsy, ry⟩
  · exact h1p
  obtain rfl := h1r
  obtain rfl := h2r
  rw [merge_node_node]
  exact pheap_link (by simp) ⟨h1p.1, h1p.2.1, h2p⟩

/-- For every label `x` over a linearly ordered `α`,
`pheap (.node x .nil .nil)`. -/
theorem pheap_singleton [LinearOrder α] (x : α) : pheap (.node x .nil .nil) := by
  simp [pheap, setTree]

theorem pheap_insert [LinearOrder α] {x : α} {h : BinaryTree α} (hr : isRoot h)
    (hp : pheap h) : pheap (insert x h) :=
  pheap_merge (by simp [isRoot]) hr (pheap_singleton x) hp

/-! ### Correctness: `getMin` lemmas -/

/-- For a tree `t` and labels `x` and `y` over a linearly
ordered `α`, if `getMin t = some x`, `isRoot t`, `pheap t`, and
`y ∈ setTree t`, then `x ≤ y`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `get_min_min`.) -/
theorem getMin_le [LinearOrder α] (t : BinaryTree α) (x y : α) (hx : getMin t = some x)
    (hr : isRoot t) (hp : pheap t) (hy : y ∈ setTree t) : x ≤ y := by
  cases t <;> grind [getMin, isRoot, pheap, setTree]

/-- For a tree `t` and a label `x` over a linearly ordered `α`,
if `getMin t = some x`, `isRoot t`, and `pheap t`, then
`IsLeast {y | y ∈ msetTree t} x`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`.) -/
theorem getMin_isLeast [LinearOrder α] (t : BinaryTree α) (x : α)
    (hx : getMin t = some x) (hr : isRoot t) (hp : pheap t) :
    IsLeast {y | y ∈ msetTree t} x := by
  refine ⟨getMin_mem t x hx, ?_⟩
  intro y hy
  exact getMin_le t x y hx hr hp (msetTree_mem.mp hy)

/-- For a binary tree `t`, if `msetTree t ≠ 0`, then
`∃ x, getMin t = some x`. No root or heap-order hypothesis is
assumed. -/
theorem getMin_defined (t : BinaryTree α) (hne : msetTree t ≠ 0) :
    ∃ x, getMin t = some x := by
  cases t with
  | nil => simp [msetTree] at hne
  | node x l r => exact ⟨x, rfl⟩

/-! ### Correctness: multiset lemmas -/

/-- For every tree `t` over a linearly ordered `α`,
`msetTree (link t) = msetTree t`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `mset_link`.) -/
theorem mset_link [LinearOrder α] (t : BinaryTree α) :
    msetTree (link t) = msetTree t := by
  fun_cases link t with
  | case3 => rfl
  | _ =>
    simp only [msetTree_node]
    ac_rfl

/-- For every tree `t` over a linearly ordered `α`,
`msetTree (pass1 t) = msetTree t`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `mset_pass1`.) -/
theorem mset_pass1 [LinearOrder α] (t : BinaryTree α) :
    msetTree (pass1 t) = msetTree t := by
  fun_induction pass1 t with
  | case1 x hsx y hsy hs ih => simp [mset_link, msetTree, ih]
  | case2 => rfl

/-- For every tree `t` over a linearly ordered `α`,
`msetTree (pass2 t) = msetTree t`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `mset_pass2`.) -/
theorem mset_pass2 [LinearOrder α] (t : BinaryTree α) :
    msetTree (pass2 t) = msetTree t := by
  induction t with
  | nil => rfl
  | node x l r _ ihr => simp [pass2, mset_link, msetTree, ihr]

/-- For trees `h1` and `h2` over a linearly ordered `α`, if
`isRoot h1` and `isRoot h2`, then
`msetTree (merge h1 h2) = msetTree h1 + msetTree h2`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `mset_merge`.) -/
theorem mset_merge [LinearOrder α] {h1 h2 : BinaryTree α} (h1r : isRoot h1)
    (h2r : isRoot h2) : msetTree (merge h1 h2) = msetTree h1 + msetTree h2 := by
  rcases h1 with _ | ⟨x, hsx, rx⟩
  · simp [merge, msetTree]
  rcases h2 with _ | ⟨y, hsy, ry⟩
  · simp [merge, msetTree]
  obtain rfl := h1r
  obtain rfl := h2r
  simp only [merge, mset_link, msetTree]
  ac_rfl

/-- For a tree `h` and a label `x` over a linearly ordered `α`,
if `isRoot h` and `getMin h = some x`, then
`msetTree (delMin h) = msetTree h - {x}`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `mset_del_min`.) -/
theorem mset_delMin [LinearOrder α] {h : BinaryTree α} (x : α) (hr : isRoot h)
    (hx : getMin h = some x) : msetTree (delMin h) = msetTree h - {x} := by
  cases h with
  | nil => simp [getMin_leaf] at hx
  | node z hs rx =>
    obtain rfl := hr
    obtain rfl : z = x := Option.some.inj hx
    simp [delMin, mset_pass2, mset_pass1, msetTree, Multiset.sub_singleton]

/-! ### Priority-queue specifications -/

/-- `PriorityQueueMergeSpec` holds for a linearly ordered `α`
on the carrier `BinaryTree α`, with empty tree `BinaryTree.nil`,
emptiness predicate `isEmpty`, operations `merge`, `insert`,
`delMin`, and `getMin`, invariant `fun t => isRoot t ∧ pheap t`, and
abstraction `msetTree`. The specification includes the definedness
clause `∀ q, (isRoot q ∧ pheap q) → msetTree q ≠ 0 →
∃ x, getMin q = some x`. (H. Brinkop and T. Nipkow, "Pairing Heap",
AFP 2016, `Pairing_Heap_Tree.thy`, `pairing: Priority_Queue_Merge`;
the definedness clause is derived here.) -/
theorem priority_queue_merge_locale [LinearOrder α] :
    PriorityQueueMergeSpec (BinaryTree.nil : BinaryTree α) isEmpty merge insert delMin getMin
      (fun t => isRoot t ∧ pheap t) msetTree := by
  refine ⟨rfl, fun t _ => (msetTree_eq_zero_iff t).symm, ?_,
    fun _ x h _ hx => mset_delMin x h.1 hx,
    fun t x h _ hx => getMin_isLeast t x hx h.1 h.2,
    fun t _ hne => getMin_defined t hne, ⟨trivial, trivial⟩,
    fun _ _ h => ⟨isRoot_insert, pheap_insert h.1 h.2⟩,
    fun _ h _ => ⟨isRoot_delMin h.1, pheap_delMin h.1 h.2⟩,
    fun _ _ h1 h2 => mset_merge h1.1 h2.1,
    fun _ _ h1 h2 => ⟨isRoot_merge h1.1 h2.1, pheap_merge h1.1 h2.1 h1.2 h2.2⟩⟩
  intro x t h
  rw [insert_eq, mset_merge (by simp [isRoot]) h.1]
  simp [msetTree, add_comm]

/-- `PriorityQueueSpec` holds for a linearly ordered `α` on the
carrier `BinaryTree α`, with empty tree `BinaryTree.nil`, operations
`merge`, `insert`, `delMin`, and `getMin`, invariant
`fun t => isRoot t ∧ pheap t`, abstraction `msetTree`, and no
emptiness-predicate argument. The specification includes the
definedness clause `∀ q, (isRoot q ∧ pheap q) → msetTree q ≠ 0 →
∃ x, getMin q = some x`. (T. Nipkow (ed.), *Functional Data
Structures and Algorithms: A Proof Assistant Approach*, ACM Books,
2025, Chapter 14, Figures 14.1–14.2, for the specification apart
from the definedness clause; H. Brinkop and T. Nipkow, "Pairing
Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, for the operations and correctness facts.
The definedness clause is derived here.) -/
theorem priority_queue_merge_book [LinearOrder α] :
    PriorityQueueSpec (BinaryTree.nil : BinaryTree α) merge insert delMin getMin
      (fun t => isRoot t ∧ pheap t) msetTree := by
  obtain ⟨hEmpty, -, hInsert, hDelete, hLeast, hDefined, invEmpty, invInsert, invDelete,
    hMerge, invMerge⟩ := priority_queue_merge_locale (α := α)
  exact ⟨hEmpty, invEmpty, hInsert, invInsert, hDelete, invDelete, hLeast, hDefined,
    hMerge, invMerge⟩

end Tree

end PairingHeap

end Cslib.Algorithms.Lean
