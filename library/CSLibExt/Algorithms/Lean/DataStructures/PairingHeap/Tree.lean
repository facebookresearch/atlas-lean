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
  have key : ∀ n : ℕ, ∀ t : BinaryTree α, numNodes t ≤ n → P t := by
    intro n
    induction n with
    | zero =>
      intro t hh
      apply step
      intro s hlt
      omega
    | succ n ih =>
      intro t hh
      apply step
      intro s hlt
      apply ih
      omega
  exact key (numNodes t) t le_rfl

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
  | node x l r ihl ihr =>
    simp only [msetTree, Multiset.mem_add, Multiset.mem_singleton,
      setTree, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | hy) | hy)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (ihl.mp hy))
      · exact Or.inr (ihr.mp hy)
    · rintro ((rfl | hy) | hy)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (ihl.mpr hy))
      · exact Or.inr (ihr.mpr hy)

/-- For every binary tree `t`, `msetTree t = 0 ↔ t = .nil`. -/
theorem msetTree_eq_zero_iff (t : BinaryTree α) :
    msetTree t = 0 ↔ t = BinaryTree.nil := by
  cases t with
  | nil => simp [msetTree_leaf]
  | node x l r =>
    constructor
    · intro hcontra
      have hc := congrArg Multiset.card hcontra
      simp only [msetTree_node, Multiset.card_add, Multiset.card_singleton,
        Multiset.card_zero] at hc
      omega
    · intro hcontra
      simp at hcontra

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
  cases t with
  | nil => simp [getMin_leaf] at hx
  | node y l r =>
    simp only [getMin_node, Option.some.injEq] at hx
    subst hx
    simp [msetTree_node]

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
  | nil => exact ⟨hs1, x, BinaryTree.nil, pass1_node_leaf hs1 x⟩
  | node y hsy hs' =>
    rw [pass1_cons2]
    obtain ⟨l, a, h⟩ := link_struct (hsx := hs1) (x := x) (hsy := hsy) (y := y)
      (hs := pass1 hs')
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
  | nil =>
    rw [pass2_cons, pass2_leaf]
    exact ⟨hs1, x, link_node_leaf hs1 x⟩
  | node y hsy hs' _ ih =>
    rw [pass2_cons]
    obtain ⟨l, a, h⟩ := ih (hs1 := hsy) y
    rw [h]
    by_cases hc : x < a
    · rw [link_eq_pos hc]
      exact ⟨.node a l hs1, x, rfl⟩
    · rw [link_eq_neg hc]
      exact ⟨.node x hs1 l, a, rfl⟩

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
  cases h1 with
  | nil => rw [merge_leaf_left]; exact h2r
  | node x hsx rx =>
    cases h2 with
    | nil => rw [merge_leaf_right]; exact h1r
    | node y hsy ry =>
      rw [merge_node_node]
      obtain ⟨l, a, h⟩ := link_struct (hsx := hsx) (x := x) (hsy := hsy) (y := y)
        (hs := BinaryTree.nil)
      rw [h]
      simp [isRoot]

/-- For a label `x` and any binary tree `h` over a linearly ordered `α`, `isRoot (insert x h)`.
Brinkop and Nipkow ("Pairing Heap", AFP 2016, `Pairing_Heap_Tree.thy`, `is_root_insert`) assume
`isRoot h`; the unconditional statement for arbitrary `h` is derived here. -/
theorem isRoot_insert [LinearOrder α] {x : α} {h : BinaryTree α} :
    isRoot (insert x h) := by
  rw [insert_eq]
  cases h with
  | nil =>
    rw [merge_leaf_right]
    simp [isRoot]
  | node y hs ry =>
    rw [merge_node_node]
    obtain ⟨l, a, h⟩ := link_struct (hsx := BinaryTree.nil) (x := x) (hsy := hs) (y := y)
      (hs := BinaryTree.nil)
    rw [h]
    simp [isRoot]

/-- For a tree `h` over a linearly ordered `α`, if `isRoot h`,
then `isRoot (delMin h)`. (H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `is_root_del_min`.) -/
theorem isRoot_delMin [LinearOrder α] {h : BinaryTree α} (hr : isRoot h) :
    isRoot (delMin h) := by
  cases h with
  | nil =>
    rw [delMin_leaf]
    simp [isRoot]
  | node x hs rx =>
    rw [isRoot_node] at hr
    subst hr
    rw [delMin_node]
    cases hs with
    | nil =>
      rw [pass1_leaf, pass2_leaf]
      simp [isRoot]
    | node y ly ry =>
      obtain ⟨la, a, ra, hpass1⟩ := pass1_struct (hs1 := ly) (x := y) (hs := ry)
      rw [hpass1]
      obtain ⟨lb, b, hpass2⟩ := pass2_struct (hs1 := la) (x := a) (hs := ra)
      rw [hpass2]
      simp [isRoot]

/-- For a tree `t` over a linearly ordered `α`, if `t ≠ .nil`
and `pheap t`, then `pheap (link t)`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pheap_link`.) -/
theorem pheap_link [LinearOrder α] {t : BinaryTree α} (hne : t ≠ .nil) (hp : pheap t) :
    pheap (link t) := by
  cases t with
  | nil => exact absurd rfl hne
  | node x hsx hs =>
    cases hs with
    | nil =>
      rw [link_node_leaf]
      exact hp
    | node y hsy hs' =>
      by_cases hc : x < y
      · rw [link_eq_pos hc]
        rw [pheap_node, pheap_node] at hp ⊢
        obtain ⟨hA, hpsx, hB, hpsy, hps'⟩ := hp
        refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro z hz
          rw [setTree_node] at hz
          simp only [Set.mem_union, Set.mem_singleton_iff] at hz
          rcases hz with (rfl | hz) | hz
          · exact le_of_lt hc
          · exact le_trans (le_of_lt hc) (hB z hz)
          · exact hA z hz
        · intro z hz
          exact hB z hz
        · exact hpsy
        · exact hpsx
        · exact hps'
      · rw [link_eq_neg hc]
        have hyx : y ≤ x := le_of_not_gt hc
        rw [pheap_node, pheap_node] at hp ⊢
        obtain ⟨hA, hpsx, hB, hpsy, hps'⟩ := hp
        refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro z hz
          rw [setTree_node] at hz
          simp only [Set.mem_union, Set.mem_singleton_iff] at hz
          rcases hz with (rfl | hz) | hz
          · exact hyx
          · exact le_trans hyx (hA z hz)
          · exact hB z hz
        · intro z hz
          exact hA z hz
        · exact hpsx
        · exact hpsy
        · exact hps'

/-- For a tree `t` over a linearly ordered `α`, if `pheap t`,
then `pheap (pass1 t)`. (H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pheap_pass1`.) -/
theorem pheap_pass1 [LinearOrder α] {t : BinaryTree α} (hp : pheap t) :
    pheap (pass1 t) := by
  induction t using binaryTree_ind with
  | step t ih =>
    cases t with
    | nil =>
      rw [pass1_leaf]
      exact hp
    | node x l r =>
      cases r with
      | nil =>
        rw [pass1_node_leaf]
        exact hp
      | node y m r' =>
        rw [pass1_cons2]
        apply pheap_link (by simp)
        rw [pheap_node, pheap_node] at hp ⊢
        obtain ⟨hA, hpl, hB, hpm, hpr'⟩ := hp
        have hlt : numNodes r' < numNodes (BinaryTree.node x l (BinaryTree.node y m r')) := by
          rw [numNodes_node, numNodes_node]; omega
        have hpass := ih r' hlt hpr'
        exact ⟨hA, hpl, hB, hpm, hpass⟩

/-- For a tree `t` over a linearly ordered `α`, if `pheap t`,
then `pheap (pass2 t)`. (H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pheap_pass2`.) -/
theorem pheap_pass2 [LinearOrder α] {t : BinaryTree α} (hp : pheap t) :
    pheap (pass2 t) := by
  induction t with
  | nil => exact hp
  | node x l r ihl ihr =>
    rw [pass2_cons]
    apply pheap_link (by simp)
    rw [pheap_node] at hp ⊢
    obtain ⟨hA, hpl, hpr⟩ := hp
    exact ⟨hA, hpl, ihr hpr⟩

/-- For a tree `t` over a linearly ordered `α`, if `isRoot t`
and `pheap t`, then `pheap (delMin t)`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pheap_del_min`.) -/
theorem pheap_delMin [LinearOrder α] {t : BinaryTree α} (hr : isRoot t) (hp : pheap t) :
    pheap (delMin t) := by
  cases t with
  | nil =>
    rw [delMin_leaf]
    exact hp
  | node x hs rx =>
    rw [isRoot_node] at hr
    subst hr
    rw [delMin_node]
    rw [pheap_node] at hp
    exact pheap_pass2 (pheap_pass1 hp.2.1)

/-- For trees `h1` and `h2` over a linearly ordered `α`, if
`isRoot h1`, `isRoot h2`, `pheap h1`, and `pheap h2`, then
`pheap (merge h1 h2)`. (H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pheap_merge`.) -/
theorem pheap_merge [LinearOrder α] {h1 h2 : BinaryTree α} (h1r : isRoot h1)
    (h2r : isRoot h2) (h1p : pheap h1) (h2p : pheap h2) :
    pheap (merge h1 h2) := by
  cases h1 with
  | nil =>
    rw [merge_leaf_left]
    exact h2p
  | node x hsx rx =>
    cases h2 with
    | nil =>
      rw [merge_leaf_right]
      exact h1p
    | node y hsy ry =>
      rw [isRoot_node] at h1r h2r
      subst h1r
      subst h2r
      rw [merge_node_node]
      apply pheap_link (by simp)
      rw [pheap_node] at h1p ⊢
      exact ⟨h1p.1, h1p.2.1, h2p⟩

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
  cases t with
  | nil => simp [getMin_leaf] at hx
  | node z l r =>
    rw [isRoot_node] at hr
    subst hr
    simp only [getMin_node, Option.some.injEq] at hx
    subst hx
    rw [pheap_node] at hp
    rw [setTree_node, setTree_leaf] at hy
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      or_false] at hy
    rcases hy with rfl | hy
    · exact le_refl _
    · exact hp.1 y hy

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
  cases t with
  | nil => rfl
  | node x hsx hs =>
    cases hs with
    | nil => rfl
    | node y hsy hs' =>
      by_cases hc : x < y
      · rw [link_eq_pos hc]
        simp only [msetTree_node]
        ac_rfl
      · rw [link_eq_neg hc]
        simp only [msetTree_node]
        ac_rfl

/-- For every tree `t` over a linearly ordered `α`,
`msetTree (pass1 t) = msetTree t`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `mset_pass1`.) -/
theorem mset_pass1 [LinearOrder α] (t : BinaryTree α) :
    msetTree (pass1 t) = msetTree t := by
  induction t using binaryTree_ind with
  | step t ih =>
    cases t with
    | nil => rfl
    | node x l r =>
      cases r with
      | nil => rfl
      | node y m r' =>
        rw [pass1_cons2, mset_link]
        have hlt : numNodes r' < numNodes (BinaryTree.node x l (BinaryTree.node y m r')) := by
          rw [numNodes_node, numNodes_node]; omega
        simp only [msetTree_node]
        rw [ih r' hlt]

/-- For every tree `t` over a linearly ordered `α`,
`msetTree (pass2 t) = msetTree t`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `mset_pass2`.) -/
theorem mset_pass2 [LinearOrder α] (t : BinaryTree α) :
    msetTree (pass2 t) = msetTree t := by
  induction t with
  | nil => rfl
  | node x l r ihl ihr =>
    rw [pass2_cons, mset_link]
    simp only [msetTree_node]
    rw [ihr]

/-- For trees `h1` and `h2` over a linearly ordered `α`, if
`isRoot h1` and `isRoot h2`, then
`msetTree (merge h1 h2) = msetTree h1 + msetTree h2`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `mset_merge`.) -/
theorem mset_merge [LinearOrder α] {h1 h2 : BinaryTree α} (h1r : isRoot h1)
    (h2r : isRoot h2) : msetTree (merge h1 h2) = msetTree h1 + msetTree h2 := by
  cases h1 with
  | nil =>
    rw [merge_leaf_left]
    simp [msetTree_leaf]
  | node x hsx rx =>
    cases h2 with
    | nil =>
      rw [merge_leaf_right]
      simp [msetTree_leaf]
    | node y hsy ry =>
      rw [isRoot_node] at h1r h2r
      subst h1r
      subst h2r
      rw [merge_node_node, mset_link]
      simp only [msetTree_node]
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
    rw [isRoot_node] at hr
    subst hr
    simp only [getMin_node, Option.some.injEq] at hx
    subst hx
    rw [delMin_node, mset_pass2, mset_pass1, msetTree_node]
    simp only [msetTree_leaf, add_zero]
    rw [Multiset.sub_singleton, Multiset.singleton_add, Multiset.erase_cons_head]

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
  unfold PriorityQueueMergeSpec
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ⟨trivial, trivial⟩, ?_, ?_, ?_, ?_⟩
  · intro t _
    exact (msetTree_eq_zero_iff t).symm
  · intro x t hinv
    obtain ⟨hr, hp⟩ := hinv
    have hroot : isRoot (BinaryTree.node x BinaryTree.nil BinaryTree.nil) := by simp [isRoot]
    rw [insert_eq]
    rw [mset_merge hroot hr]
    simp only [msetTree_node, msetTree_leaf, add_zero]
    exact add_comm _ _
  · intro t x hinv _ hx
    obtain ⟨hr, -⟩ := hinv
    exact mset_delMin x hr hx
  · intro t x hinv _ hx
    obtain ⟨hr, hp⟩ := hinv
    exact getMin_isLeast t x hx hr hp
  · intro t _ hne
    exact getMin_defined t hne
  · intro x t hinv
    obtain ⟨hr, hp⟩ := hinv
    exact ⟨isRoot_insert, pheap_insert hr hp⟩
  · intro t hinv _
    obtain ⟨hr, hp⟩ := hinv
    exact ⟨isRoot_delMin hr, pheap_delMin hr hp⟩
  · intro t1 t2 hinv1 hinv2
    obtain ⟨hr1, -⟩ := hinv1
    obtain ⟨hr2, -⟩ := hinv2
    exact mset_merge hr1 hr2
  · intro t1 t2 hinv1 hinv2
    obtain ⟨hr1, hp1⟩ := hinv1
    obtain ⟨hr2, hp2⟩ := hinv2
    exact ⟨isRoot_merge hr1 hr2, pheap_merge hr1 hr2 hp1 hp2⟩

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
  unfold PriorityQueueSpec
  refine ⟨rfl, ⟨trivial, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t hinv
    obtain ⟨hr, hp⟩ := hinv
    have hroot : isRoot (BinaryTree.node x BinaryTree.nil BinaryTree.nil) := by simp [isRoot]
    rw [insert_eq, mset_merge hroot hr]
    simp only [msetTree_node, msetTree_leaf, add_zero]
    exact add_comm _ _
  · intro x t hinv
    obtain ⟨hr, hp⟩ := hinv
    exact ⟨isRoot_insert, pheap_insert hr hp⟩
  · intro t x hinv _ hx
    obtain ⟨hr, -⟩ := hinv
    exact mset_delMin x hr hx
  · intro t hinv _
    obtain ⟨hr, hp⟩ := hinv
    exact ⟨isRoot_delMin hr, pheap_delMin hr hp⟩
  · intro t x hinv _ hx
    obtain ⟨hr, hp⟩ := hinv
    exact getMin_isLeast t x hx hr hp
  · intro t _ hne
    exact getMin_defined t hne
  · intro t1 t2 hinv1 hinv2
    obtain ⟨hr1, -⟩ := hinv1
    obtain ⟨hr2, -⟩ := hinv2
    exact mset_merge hr1 hr2
  · intro t1 t2 hinv1 hinv2
    obtain ⟨hr1, hp1⟩ := hinv1
    obtain ⟨hr2, hp2⟩ := hinv2
    exact ⟨isRoot_merge hr1 hr2, pheap_merge hr1 hr2 hp1 hp2⟩

end Tree

end PairingHeap

end Cslib.Algorithms.Lean
