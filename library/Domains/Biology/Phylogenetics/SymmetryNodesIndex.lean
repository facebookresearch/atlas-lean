/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.RealExpRAM.Storage
public import MathlibExt.Combinatorics.Enumerative.CollessIndex
public import MathlibExt.Combinatorics.Enumerative.HortonPruning
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
import MathlibExt.NumberTheory.DigitCarryBalance
import Mathlib.Combinatorics.Colex

/-!
# Extremal values of the symmetry nodes index

A rooted binary tree is taken here up to isomorphism, without leaf labels and with unordered
children: it is a shape `MathlibExt.Combinatorics.Horton.Shape`, a drawing `PlaneTree Unit` up to
exchanging the two children at internal vertices. An internal vertex is a symmetry node when its
two pendant subtrees have the same shape, that is, when the shapes of its two children are equal.
Kersting and Fischer measure the balance of a tree $T$ with $n$ leaves by its symmetry nodes index
$\mathrm{SNI}(T) = (n - 1) - s(T)$, the number of internal vertices that are not symmetry nodes,
$s(T)$ being the number of symmetry nodes. They determine its greatest and least values on the
trees with $n$ leaves, the trees attaining them, and the number of trees attaining the least
value.

## Main definitions

* `symmetryNodeCount`: the number $s(T)$ of symmetry nodes of a tree.
* `symmetryNodesIndex`: the symmetry nodes index $\mathrm{SNI}(T) = (n - 1) - s(T)$.
* `fullyBalanced`: the fully balanced tree of height $k$, with $2^k$ leaves.
* `replaceLeaves`: the tree obtained from a leaf-labelled drawing by replacing each leaf by a tree.
* `weightTrees`: the rooted binary weight trees for $n$: a top tree with one leaf for each one in
  the binary expansion of $n$, the leaf for $2^i$ replaced by the fully balanced tree of height $i$.
* `Cost.preorderEdges`, `Cost.input` and `Cost.Outputs`: the edges of a drawing with its vertices
  numbered in preorder, the input of a program of the unit-cost real RAM computing the index (the
  number of leaves and the edge matrix of a drawing), and the condition that its final memory
  holds the index.

## Main results

* `symmetryNodesIndex_extremal`: the recursion of the index at the root; for $n \ge 2$ its greatest
  value $n - 2$, attained only by the caterpillar; its least value $\mathrm{wt}(n) - 1$, attained
  exactly by the weight trees, where $\mathrm{wt}(n)$ is the binary weight of $n$; the number
  $(2\,\mathrm{wt}(n) - 3)!!$ of trees attaining it; and the trees of index $0$, the fully balanced
  trees.

## Implementation notes

* The binary weight $\mathrm{wt}(n)$, the number of ones in the binary expansion of $n$, is the sum
  of the binary digits `(Nat.digits 2 n).sum`.
* `symmetryNodeCount` counts the symmetry nodes of a drawing of the shape; all drawings of a shape
  give the same count. Its values are given by `symmetryNodeCount_leaf` and
  `symmetryNodeCount_fork`.
* The caterpillar with $n \ge 1$ leaves is `(Horton.fork Horton.leaf)^[n - 1] Horton.leaf`: starting
  from the one-leaf tree, a new leaf is joined $n - 1$ times at a new root.
* `fullyBalanced k` is the shape of the drawings all of whose leaves have depth $k$, in the sense of
  `PlaneTree.AllLeavesAtDepth` (`shape_eq_fullyBalanced_iff`).
* The trees attaining the least value are counted as shapes.
* Kersting and Fischer state that the index can be computed in time and memory $O(n)$
  (Theorem 3.1 of the arXiv version). For the unit-cost real RAM
  `Cslib.Computability.RealExpRAM`, with the input `Cost.input`, the output condition
  `Cost.Outputs` and the memory words `Cslib.Computability.RealExpRAM.usedWords` that a run reads
  or writes, that bound is the target `symmetryNodesIndex_linear_time_and_space` of
  `WantedExt.Biology.Phylogenetics.SymmetryNodesIndexWanted`.
* `Cost.linear_time_and_space_of_linear_time`: the time bound of that target implies its time and
  memory bounds together.

## References

* [S. J. Kersting and M. Fischer, *Measuring tree balance using symmetry nodes -- a new balance
  index and its extremal properties*][kersting2021symmetrynodes], arXiv version 2, the version read
  here.
* [S. J. Kersting and M. Fischer, *Measuring tree balance using symmetry nodes --- a new balance
  index and its extremal properties*, Mathematical Biosciences 341 (2021), 108690 (not read;
  unverified)][kersting2021symmetrynodesMB], the published version.
-/

namespace Domains.Biology.Phylogenetics.SymmetryNodesIndex

open MathlibExt.Combinatorics MathlibExt.Biology.Phylogenetics.TreeCount
open scoped Nat

/-! ### Equality of shapes -/

-- Two unlabelled drawings have the same shape: both are leaves, or both are forks whose children
-- match in shape, in the same or in the exchanged order.
private def SameShape : PlaneTree Unit → PlaneTree Unit → Prop
  | .leaf _, .leaf _ => True
  | .node l r, .node l' r' => (SameShape l l' ∧ SameShape r r') ∨ (SameShape l r' ∧ SameShape r l')
  | .leaf _, .node _ _ => False
  | .node _ _, .leaf _ => False

private theorem sameShape_refl : ∀ t : PlaneTree Unit, SameShape t t
  | .leaf _ => by simp [SameShape]
  | .node l r => by simpa [SameShape] using Or.inl ⟨sameShape_refl l, sameShape_refl r⟩

private theorem sameShape_symm {s t : PlaneTree Unit} (h : SameShape s t) : SameShape t s := by
  induction s generalizing t with
  | leaf a => cases t <;> simp_all [SameShape]
  | node l r ihl ihr =>
    cases t with
    | leaf b => simp [SameShape] at h
    | node l' r' =>
      simp only [SameShape] at h ⊢
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨ihl h₁, ihr h₂⟩
      · exact Or.inr ⟨ihr h₂, ihl h₁⟩

private theorem sameShape_trans {s t u : PlaneTree Unit} (h₁ : SameShape s t)
    (h₂ : SameShape t u) : SameShape s u := by
  induction s generalizing t u with
  | leaf a =>
    cases t with
    | leaf b => cases u <;> simp_all [SameShape]
    | node _ _ => simp [SameShape] at h₁
  | node l r ihl ihr =>
    cases t with
    | leaf b => simp [SameShape] at h₁
    | node l' r' =>
      cases u with
      | leaf c => simp [SameShape] at h₂
      | node l'' r'' =>
        simp only [SameShape] at h₁ h₂ ⊢
        rcases h₁ with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;> rcases h₂ with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩
        · exact Or.inl ⟨ihl a₁ b₁, ihr a₂ b₂⟩
        · exact Or.inr ⟨ihl a₁ b₁, ihr a₂ b₂⟩
        · exact Or.inr ⟨ihl a₁ b₂, ihr a₂ b₁⟩
        · exact Or.inl ⟨ihl a₁ b₂, ihr a₂ b₁⟩

private theorem sameShape_of_swap {s t : PlaneTree Unit} (h : PlaneTree.Swap s t) :
    SameShape s t := by
  induction h with
  | root l r => simpa [SameShape] using Or.inr ⟨sameShape_refl l, sameShape_refl r⟩
  | left r _ ih => simpa [SameShape] using Or.inl ⟨ih, sameShape_refl r⟩
  | right l _ ih => simpa [SameShape] using Or.inl ⟨sameShape_refl l, ih⟩

private theorem eqvGen_of_sameShape {s t : PlaneTree Unit} (h : SameShape s t) :
    Relation.EqvGen PlaneTree.Swap s t := by
  induction s generalizing t with
  | leaf a =>
    cases t with
    | leaf b => exact .refl _
    | node _ _ => simp [SameShape] at h
  | node l r ihl ihr =>
    cases t with
    | leaf b => simp [SameShape] at h
    | node l' r' =>
      simp only [SameShape] at h
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact PlaneTree.eqvGen_swap_node (ihl h₁) (ihr h₂)
      · exact .trans _ _ _ (PlaneTree.eqvGen_swap_node (ihl h₁) (ihr h₂)) (.rel _ _ (.root r' l'))

private theorem shape_eq_shape_iff {s t : PlaneTree Unit} :
    Horton.shape s = Horton.shape t ↔ SameShape s t := by
  refine ⟨fun h => ?_, fun h => Quot.eqvGen_sound (eqvGen_of_sameShape h)⟩
  have h' : Relation.EqvGen PlaneTree.Swap s t := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact sameShape_of_swap h
  | refl => exact sameShape_refl _
  | symm _ _ _ ih => exact sameShape_symm ih
  | trans _ _ _ _ _ ih ih' => exact sameShape_trans ih ih'

private theorem fork_shape (l r : PlaneTree Unit) :
    Horton.fork (Horton.shape l) (Horton.shape r) = Horton.shape (.node l r) := rfl

private theorem fork_eq_fork_iff {S T S' T' : Horton.Shape} :
    Horton.fork S T = Horton.fork S' T' ↔ (S = S' ∧ T = T') ∨ (S = T' ∧ T = S') := by
  induction S using Quot.ind with | _ l =>
  induction T using Quot.ind with | _ r =>
  induction S' using Quot.ind with | _ l' =>
  induction T' using Quot.ind with | _ r' =>
  change Horton.fork (Horton.shape l) (Horton.shape r) = Horton.fork (Horton.shape l')
      (Horton.shape r') ↔ (Horton.shape l = Horton.shape l' ∧ Horton.shape r = Horton.shape r') ∨
    (Horton.shape l = Horton.shape r' ∧ Horton.shape r = Horton.shape l')
  simp only [fork_shape, shape_eq_shape_iff, SameShape]

private theorem leaf_ne_fork (S T : Horton.Shape) : Horton.leaf ≠ Horton.fork S T := by
  induction S using Quot.ind with | _ l =>
  induction T using Quot.ind with | _ r =>
  change Horton.shape (.leaf ()) ≠ Horton.fork (Horton.shape l) (Horton.shape r)
  simp [fork_shape, shape_eq_shape_iff, SameShape]

-- Induction over shapes: every shape is the leaf or the fork of two shapes.
private theorem shape_induction {P : Horton.Shape → Prop} (leaf : P Horton.leaf)
    (fork : ∀ S T, P S → P T → P (Horton.fork S T)) (T : Horton.Shape) : P T := by
  induction T using Quot.ind with | _ t =>
  induction t with
  | leaf a => exact leaf
  | node l r ihl ihr => exact fork _ _ ihl ihr

private theorem leafCount_pos (T : Horton.Shape) : 0 < Horton.leafCount T := by
  induction T using shape_induction with
  | leaf => simp
  | fork S T hS _ => simp only [Horton.leafCount_fork]; omega

private theorem eq_leaf_of_leafCount_eq_one {T : Horton.Shape} (h : Horton.leafCount T = 1) :
    T = Horton.leaf := by
  induction T using shape_induction with
  | leaf => rfl
  | fork S U _ _ =>
    have := leafCount_pos S
    have := leafCount_pos U
    simp only [Horton.leafCount_fork] at h
    omega

/-! ### Symmetry nodes -/

open Classical in
-- The number of internal vertices of a drawing whose two subtrees have the same shape.
private noncomputable def drawingSymmetryNodes : PlaneTree Unit → ℕ
  | .leaf _ => 0
  | .node l r => drawingSymmetryNodes l + drawingSymmetryNodes r +
      if Horton.shape l = Horton.shape r then 1 else 0

private theorem drawingSymmetryNodes_swap {s t : PlaneTree Unit} (h : PlaneTree.Swap s t) :
    drawingSymmetryNodes s = drawingSymmetryNodes t := by
  induction h with
  | root l r =>
    rcases eq_or_ne (Horton.shape l) (Horton.shape r) with e | e
    · simp only [drawingSymmetryNodes, e, ↓reduceIte]; omega
    · simp only [drawingSymmetryNodes, e, Ne.symm e, ↓reduceIte]; omega
  | @left l l' r h ih =>
    have e : Horton.shape l = Horton.shape l' := Quot.sound h
    simp only [drawingSymmetryNodes]
    rw [ih, e]
  | @right l r r' h ih =>
    have e : Horton.shape r = Horton.shape r' := Quot.sound h
    simp only [drawingSymmetryNodes]
    rw [ih, e]

-- The value is not exposed: `symmetryNodeCount_leaf` and `symmetryNodeCount_fork` give it.
/-- **Symmetry nodes.** A rooted binary tree $T$ here is taken up to isomorphism, without leaf
labels and with unordered children. An internal vertex of $T$ is a *symmetry node* when its two
maximal pendant subtrees, the subtrees rooted at its two children, have the same shape (are
isomorphic). This is the number $s(T)$ of symmetry nodes of $T$. Equivalently, $s(T) = 0$ when $T$
is the one-leaf tree, and when the root of $T$ has the pendant subtrees $T_a$ and $T_b$,
$s(T) = s(T_a) + s(T_b) + 1$ if $T_a$ and $T_b$ have the same shape and $s(T) = s(T_a) + s(T_b)$
otherwise.

Source: [S. J. Kersting and M. Fischer, *Measuring tree balance using symmetry nodes -- a new
balance index and its extremal properties* (Section 2, p. 3)][kersting2021symmetrynodes]; the
recursive description is derived here. -/
public noncomputable def symmetryNodeCount : Horton.Shape → ℕ :=
  Quot.lift drawingSymmetryNodes fun _ _ h => drawingSymmetryNodes_swap h

private theorem symmetryNodeCount_leaf' : symmetryNodeCount Horton.leaf = 0 := rfl

open Classical in
private theorem symmetryNodeCount_fork' (S T : Horton.Shape) :
    symmetryNodeCount (Horton.fork S T) =
      symmetryNodeCount S + symmetryNodeCount T + if S = T then 1 else 0 := by
  induction S using Quot.ind with | _ l =>
  induction T using Quot.ind with | _ r =>
  rfl

-- The one-leaf tree has no symmetry node.
@[simp] public theorem symmetryNodeCount_leaf : symmetryNodeCount Horton.leaf = 0 :=
  symmetryNodeCount_leaf'

-- The symmetry nodes of a fork are those of its two subtrees, and its root when the two subtrees
-- have the same shape.
public theorem symmetryNodeCount_fork [DecidableEq Horton.Shape] (S T : Horton.Shape) :
    symmetryNodeCount (Horton.fork S T) =
      symmetryNodeCount S + symmetryNodeCount T + if S = T then 1 else 0 := by
  rcases eq_or_ne S T with h | h <;> simp [symmetryNodeCount_fork', h]

/-! ### The index, fully balanced trees and weight trees -/

/-- **The symmetry nodes index.** A rooted binary tree $T$ here is taken up to isomorphism, without
leaf labels and with unordered children; an internal vertex of $T$ is a symmetry node when its two
maximal pendant subtrees have the same shape. For a rooted binary tree $T$ with $n$ leaves and
$s(T)$ symmetry nodes, the symmetry nodes index is $\mathrm{SNI}(T) = (n - 1) - s(T)$, the number
of internal vertices of $T$ that are not symmetry nodes. The subtraction is that of natural
numbers and does not truncate: $s(T) \le n - 1$, the number of internal vertices of $T$.

Source: [S. J. Kersting and M. Fischer, *Measuring tree balance using symmetry nodes -- a new
balance index and its extremal properties* (Definition 2.1, p. 4)][kersting2021symmetrynodes]. -/
@[expose] public noncomputable def symmetryNodesIndex (T : Horton.Shape) : ℕ :=
  Horton.leafCount T - 1 - symmetryNodeCount T

/-- **The fully balanced tree.** A rooted binary tree here is taken up to isomorphism, without leaf
labels and with unordered children. The fully balanced tree $T^{\mathrm{fb}}_k$ of height $k$ is
the one-leaf tree for $k = 0$ and, for $k \ge 1$, the tree whose root has two copies of
$T^{\mathrm{fb}}_{k-1}$ as pendant subtrees. It has $2^k$ leaves, each at distance $k$ from the
root.

Source: derived here, for the fully balanced tree of height $k$ of [S. J. Kersting and M. Fischer,
*Measuring tree balance using symmetry nodes -- a new balance index and its extremal properties*
(Section 2, p. 4)][kersting2021symmetrynodes], which is defined there as the unique rooted binary
tree with $2^k$ leaves all of whose internal vertices are symmetry nodes. -/
@[expose] public def fullyBalanced : ℕ → Horton.Shape
  | 0 => Horton.leaf
  | k + 1 => Horton.fork (fullyBalanced k) (fullyBalanced k)

/-- **Replacing the leaves of a tree by trees.** Let $t$ be a planar rooted binary tree whose leaves
carry labels from a type $\alpha$, the same label possibly on several leaves, and let $f$ assign to
each label $a$ a rooted binary tree $f(a)$, taken up to isomorphism, without leaf labels and with
unordered children. This is the rooted binary tree, taken in the same way, obtained from $t$ by
replacing each leaf, with label $a$, by $f(a)$, the root of $f(a)$ taking the place of the leaf.

Source: derived here. -/
@[expose] public def replaceLeaves {α : Type*} (f : α → Horton.Shape) :
    PlaneTree α → Horton.Shape
  | .leaf a => f a
  | .node l r => Horton.fork (replaceLeaves f l) (replaceLeaves f r)

/-- **Rooted binary weight trees.** A rooted binary tree here is taken up to isomorphism, without
leaf labels and with unordered children. Let $n \ge 1$ have the binary expansion
$n = \sum_i n_i 2^i$, with digits $n_i \in \{0, 1\}$, and binary weight
$\mathrm{wt}(n) = \sum_i n_i$. The rooted binary weight trees for $n$ are the trees obtained from a
rooted binary tree $T^{\mathrm{top}}$ with $\mathrm{wt}(n)$ leaves, the top tree, by replacing its
leaves, in any order, by the fully balanced trees $T^{\mathrm{fb}}_i$ of the heights $i$ with
$n_i = 1$, each used once (a weight tree for $n$ has $n$ leaves). This is the set $\mathcal{T}_n$
of these trees: the top tree is a planar rooted binary tree whose leaves carry the heights $i$ with
$n_i = 1$ as labels, each on exactly one leaf, and its leaf with label $i$ is replaced by
$T^{\mathrm{fb}}_i$. For $n = 0$ the set is empty.

Source: [S. J. Kersting and M. Fischer, *Measuring tree balance using symmetry nodes -- a new
balance index and its extremal properties* (Definition 3.4, p. 6)][kersting2021symmetrynodes]. -/
@[expose] public def weightTrees (n : ℕ) : Set Horton.Shape :=
  {T | ∃ top : PlaneTree ℕ, top.leaves = (n.bitIndices : Multiset ℕ) ∧
    replaceLeaves fullyBalanced top = T}

/-! ### The root recursion -/

private theorem symmetryNodeCount_le' (T : Horton.Shape) :
    symmetryNodeCount T ≤ Horton.leafCount T - 1 := by
  induction T using shape_induction with
  | leaf => simp
  | fork S U hS hU =>
    have := leafCount_pos S
    have := leafCount_pos U
    rw [symmetryNodeCount_fork', Horton.leafCount_fork]
    split_ifs <;> omega

-- A tree with `n` leaves has at most `n - 1` symmetry nodes, as many as its internal vertices.
public theorem symmetryNodeCount_le (T : Horton.Shape) :
    symmetryNodeCount T ≤ Horton.leafCount T - 1 :=
  symmetryNodeCount_le' T

private theorem symmetryNodesIndex_leaf' : symmetryNodesIndex Horton.leaf = 0 := by
  simp [symmetryNodesIndex]

private theorem symmetryNodesIndex_fork_self (S : Horton.Shape) :
    symmetryNodesIndex (Horton.fork S S) = symmetryNodesIndex S + symmetryNodesIndex S := by
  have := symmetryNodeCount_le' S
  have := leafCount_pos S
  simp only [symmetryNodesIndex, symmetryNodeCount_fork', Horton.leafCount_fork, ↓reduceIte]
  omega

private theorem symmetryNodesIndex_fork_of_ne {S T : Horton.Shape} (h : S ≠ T) :
    symmetryNodesIndex (Horton.fork S T) = symmetryNodesIndex S + symmetryNodesIndex T + 1 := by
  have := symmetryNodeCount_le' S
  have := symmetryNodeCount_le' T
  have := leafCount_pos S
  have := leafCount_pos T
  simp only [symmetryNodesIndex, symmetryNodeCount_fork', Horton.leafCount_fork, h, ↓reduceIte]
  omega

/-! ### The greatest value -/

-- For `k ≥ 1`, the caterpillar with `k + 1` leaves joins a leaf and the caterpillar with `k`
-- leaves at its root.
private theorem iterate_fork_leaf_of_pos {k : ℕ} (hk : 1 ≤ k) :
    (Horton.fork Horton.leaf)^[k] Horton.leaf =
      Horton.fork Horton.leaf ((Horton.fork Horton.leaf)^[k - 1] Horton.leaf) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact Function.iterate_succ_apply' _ _ _

private theorem leafCount_iterate_fork_leaf :
    ∀ m : ℕ, Horton.leafCount ((Horton.fork Horton.leaf)^[m] Horton.leaf) = m + 1
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', Horton.leafCount_fork, leafCount_iterate_fork_leaf m,
      Horton.leafCount_leaf, Nat.add_comm]

private theorem symmetryNodeCount_caterpillar_aux (T : Horton.Shape)
    (hT : 2 ≤ Horton.leafCount T) :
    1 ≤ symmetryNodeCount T ∧ (symmetryNodeCount T = 1 ↔
      T = (Horton.fork Horton.leaf)^[Horton.leafCount T - 1] Horton.leaf) := by
  induction T using shape_induction with
  | leaf => simp at hT
  | fork S U ihS ihU =>
    have hS := leafCount_pos S
    have hU := leafCount_pos U
    rw [symmetryNodeCount_fork', Horton.leafCount_fork]
    rcases Nat.lt_or_ge 1 (Horton.leafCount S) with hS2 | hS1 <;>
      rcases Nat.lt_or_ge 1 (Horton.leafCount U) with hU2 | hU1
    · -- both subtrees have at least two leaves
      obtain ⟨a, -⟩ := ihS hS2
      obtain ⟨b, -⟩ := ihU hU2
      refine ⟨by split_ifs <;> omega, ⟨fun h => by split_ifs at h <;> omega, fun h => ?_⟩⟩
      rw [iterate_fork_leaf_of_pos (by omega), fork_eq_fork_iff] at h
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · rw [h, Horton.leafCount_leaf] at hS2; omega
      · rw [h, Horton.leafCount_leaf] at hU2; omega
    · -- the right subtree is a leaf
      have hU' := eq_leaf_of_leafCount_eq_one (by omega : Horton.leafCount U = 1)
      subst hU'
      have hne : S ≠ Horton.leaf :=
        ne_of_apply_ne Horton.leafCount (by rw [Horton.leafCount_leaf]; omega)
      obtain ⟨a, ha⟩ := ihS hS2
      simp only [hne, ↓reduceIte, symmetryNodeCount_leaf', Horton.leafCount_leaf, Nat.add_zero,
        Nat.add_sub_cancel]
      rw [iterate_fork_leaf_of_pos hS2.le, Horton.fork_comm S, fork_eq_fork_iff]
      refine ⟨a, ?_⟩
      rw [ha]
      constructor
      · intro h; exact Or.inl ⟨rfl, h⟩
      · rintro (⟨-, h⟩ | ⟨-, h⟩)
        · exact h
        · exact absurd h hne
    · -- the left subtree is a leaf
      have hS' := eq_leaf_of_leafCount_eq_one (by omega : Horton.leafCount S = 1)
      subst hS'
      have hne : Horton.leaf ≠ U :=
        ne_of_apply_ne Horton.leafCount (by rw [Horton.leafCount_leaf]; omega)
      obtain ⟨b, hb⟩ := ihU hU2
      simp only [hne, ↓reduceIte, symmetryNodeCount_leaf', Horton.leafCount_leaf, Nat.add_zero,
        Nat.zero_add, Nat.add_sub_cancel_left]
      rw [iterate_fork_leaf_of_pos hU2.le, fork_eq_fork_iff]
      refine ⟨b, ?_⟩
      rw [hb]
      constructor
      · intro h; exact Or.inl ⟨rfl, h⟩
      · rintro (⟨-, h⟩ | ⟨-, h⟩)
        · exact h
        · exact absurd h hne.symm
    · -- both subtrees are leaves
      have hS' := eq_leaf_of_leafCount_eq_one (by omega : Horton.leafCount S = 1)
      have hU' := eq_leaf_of_leafCount_eq_one (by omega : Horton.leafCount U = 1)
      subst hS' hU'
      simp

private theorem max_part (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest (symmetryNodesIndex '' {T | Horton.leafCount T = n}) (n - 2) ∧
      ∀ T, Horton.leafCount T = n →
        (symmetryNodesIndex T = n - 2 ↔ T = (Horton.fork Horton.leaf)^[n - 1] Horton.leaf) := by
  have hcat : Horton.leafCount ((Horton.fork Horton.leaf)^[n - 1] Horton.leaf) = n := by
    rw [leafCount_iterate_fork_leaf]
    omega
  have key : ∀ T, Horton.leafCount T = n →
      (symmetryNodesIndex T = n - 2 ↔ T = (Horton.fork Horton.leaf)^[n - 1] Horton.leaf) ∧
        symmetryNodesIndex T ≤ n - 2 := by
    intro T hT
    obtain ⟨h1, h2⟩ := symmetryNodeCount_caterpillar_aux T (by omega)
    have := symmetryNodeCount_le' T
    rw [hT] at h2 this
    rw [← h2, symmetryNodesIndex, hT]
    exact ⟨by omega, by omega⟩
  refine ⟨⟨⟨_, hcat, (key _ hcat).1.2 rfl⟩, ?_⟩, fun T hT => (key T hT).1⟩
  rintro _ ⟨T, hT, rfl⟩
  exact (key T hT).2

/-! ### The binary weight -/

private theorem digits_sum_two_mul (n : ℕ) :
    (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
  obtain rfl | hn := n.eq_zero_or_pos
  · rfl
  have h : Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n := by
    rw [Nat.digits_def' one_lt_two (by omega), Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos]
  rw [h, List.sum_cons, zero_add]

private theorem digits_sum_two_mul_add_one (n : ℕ) :
    (Nat.digits 2 (2 * n + 1)).sum = (Nat.digits 2 n).sum + 1 := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2, List.sum_cons, Nat.add_comm]

private theorem digits_sum_eq_length (n : ℕ) : (Nat.digits 2 n).sum = n.bitIndices.length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [digits_sum_two_mul, Nat.bitIndices_two_mul, List.length_map, ih m (by omega)]
    · rw [digits_sum_two_mul_add_one, Nat.bitIndices_two_mul_add_one, List.length_cons,
        List.length_map, ih m (by omega)]

private theorem bitIndices_ne_nil {n : ℕ} (hn : n ≠ 0) : n.bitIndices ≠ [] := fun h =>
  hn ((Nat.sum_map_two_pow_bitIndices n).symm.trans (by rw [h]; rfl))

private theorem one_le_length_bitIndices {n : ℕ} (hn : 1 ≤ n) : 1 ≤ n.bitIndices.length :=
  List.length_pos_iff.mpr (bitIndices_ne_nil (by omega))

-- Binary addition without carries: when the digit sums of `a` and `b` add up to that of `a + b`,
-- the two binary expansions have their ones in disjoint positions.
private theorem bitIndices_add_of_digits_sum_eq (s : ℕ) : ∀ a b, a + b = s →
    (Nat.digits 2 (a + b)).sum = (Nat.digits 2 a).sum + (Nat.digits 2 b).sum →
      ((a + b).bitIndices : Multiset ℕ) = a.bitIndices + b.bitIndices := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro a b hab h
  obtain ⟨a', rfl | rfl⟩ := Nat.even_or_odd' a <;> obtain ⟨b', rfl | rfl⟩ := Nat.even_or_odd' b
  · rcases Nat.eq_zero_or_pos (a' + b') with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : a' = 0 ∧ b' = 0 := by omega
      simp
    rw [show 2 * a' + 2 * b' = 2 * (a' + b') by ring] at h ⊢
    rw [digits_sum_two_mul, digits_sum_two_mul, digits_sum_two_mul] at h
    rw [Nat.bitIndices_two_mul, Nat.bitIndices_two_mul, Nat.bitIndices_two_mul,
      ← Multiset.map_coe, ← Multiset.map_coe, ← Multiset.map_coe,
      ih (a' + b') (by omega) a' b' rfl h, Multiset.map_add]
  · rw [show 2 * a' + (2 * b' + 1) = 2 * (a' + b') + 1 by ring] at h ⊢
    rw [digits_sum_two_mul_add_one, digits_sum_two_mul, digits_sum_two_mul_add_one] at h
    rw [Nat.bitIndices_two_mul, Nat.bitIndices_two_mul_add_one, Nat.bitIndices_two_mul_add_one,
      ← Multiset.cons_coe, ← Multiset.cons_coe, ← Multiset.map_coe, ← Multiset.map_coe,
      ← Multiset.map_coe, ih (a' + b') (by omega) a' b' rfl (by omega), Multiset.map_add,
      Multiset.add_cons]
  · rw [show 2 * a' + 1 + 2 * b' = 2 * (a' + b') + 1 by ring] at h ⊢
    rw [digits_sum_two_mul_add_one, digits_sum_two_mul_add_one, digits_sum_two_mul] at h
    rw [Nat.bitIndices_two_mul, Nat.bitIndices_two_mul_add_one, Nat.bitIndices_two_mul_add_one,
      ← Multiset.cons_coe, ← Multiset.cons_coe, ← Multiset.map_coe, ← Multiset.map_coe,
      ← Multiset.map_coe, ih (a' + b') (by omega) a' b' rfl (by omega), Multiset.map_add,
      Multiset.cons_add]
  · -- Two odd numbers: the carry out of the last position loses a one.
    exfalso
    rw [show 2 * a' + 1 + (2 * b' + 1) = 2 * (a' + b' + 1) by ring, digits_sum_two_mul,
      digits_sum_two_mul_add_one, digits_sum_two_mul_add_one] at h
    have h₁ := Nat.sum_digits_add_le (by norm_num : 1 < 2) (a' + b') 1
    have h₂ := Nat.sum_digits_add_le (by norm_num : 1 < 2) a' b'
    have h₃ : (Nat.digits 2 1).sum = 1 := by norm_num
    omega

/-! ### Fully balanced trees and weight trees -/

-- The fully balanced tree of height `k` has `2 ^ k` leaves.
@[simp] public theorem leafCount_fullyBalanced :
    ∀ k : ℕ, Horton.leafCount (fullyBalanced k) = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    rw [fullyBalanced, Horton.leafCount_fork, leafCount_fullyBalanced k, ← two_mul, pow_succ']

-- A drawing has the shape of the fully balanced tree of height `k` exactly when all its leaves have
-- depth `k`.
public theorem shape_eq_fullyBalanced_iff (t : PlaneTree Unit) (k : ℕ) :
    Horton.shape t = fullyBalanced k ↔ t.AllLeavesAtDepth k := by
  constructor
  · intro h
    induction t generalizing k with
    | leaf a =>
      cases k with
      | zero => exact .leaf a
      | succ k => exact absurd h (leaf_ne_fork _ _)
    | node l r ihl ihr =>
      cases k with
      | zero => exact absurd ((fork_shape l r).trans h).symm (leaf_ne_fork _ _)
      | succ k =>
        rw [← fork_shape, fullyBalanced, fork_eq_fork_iff] at h
        rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact .node (ihl k h₁) (ihr k h₂)
        · exact .node (ihl k h₁) (ihr k h₂)
  · intro h
    induction h with
    | leaf a => rfl
    | node _ _ ihl ihr => rw [← fork_shape, ihl, ihr]; rfl

private theorem symmetryNodesIndex_fullyBalanced :
    ∀ k : ℕ, symmetryNodesIndex (fullyBalanced k) = 0
  | 0 => symmetryNodesIndex_leaf'
  | k + 1 => (symmetryNodesIndex_fork_self _).trans (by rw [symmetryNodesIndex_fullyBalanced k])

private theorem leafCount_replaceLeaves (top : PlaneTree ℕ) :
    Horton.leafCount (replaceLeaves fullyBalanced top) = (top.leaves.map (2 ^ ·)).sum := by
  induction top with
  | leaf i => simp [replaceLeaves, PlaneTree.leaves]
  | node l r hl hr =>
    rw [replaceLeaves, Horton.leafCount_fork, hl, hr, PlaneTree.leaves, Multiset.map_add,
      Multiset.sum_add]

-- Binary expansions are unique: a finite set of exponents is determined by its sum of powers of
-- two.
private theorem eq_of_sum_map_two_pow_eq {A B : Multiset ℕ} (hA : A.Nodup) (hB : B.Nodup)
    (h : (A.map (2 ^ ·)).sum = (B.map (2 ^ ·)).sum) : A = B := by
  have key : A.toFinset = B.toFinset := by
    apply Finset.geomSum_injective (le_refl 2)
    simp only [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hA.dedup, hB.dedup]
    exact h
  rw [← hA.dedup, ← hB.dedup, ← Multiset.toFinset_val, ← Multiset.toFinset_val, key]

private theorem card_leaves_pos {α : Type*} (t : PlaneTree α) : 0 < t.leaves.card :=
  Multiset.card_pos.mpr (PlaneTree.leaves_ne_zero t)

private theorem two_le_card_leaves_node {α : Type*} (l r : PlaneTree α) :
    2 ≤ (PlaneTree.node l r).leaves.card := by
  rw [PlaneTree.leaves, Multiset.card_add]
  exact Nat.add_le_add (card_leaves_pos l) (card_leaves_pos r)

private theorem symmetryNodesIndex_replaceLeaves (top : PlaneTree ℕ) (h : top.leaves.Nodup) :
    symmetryNodesIndex (replaceLeaves fullyBalanced top) = top.leaves.card - 1 := by
  induction top with
  | leaf i => simp [replaceLeaves, PlaneTree.leaves, symmetryNodesIndex_fullyBalanced]
  | node l r hl hr =>
    obtain ⟨hnl, hnr, hd⟩ := Multiset.nodup_add.mp h
    have hne : replaceLeaves fullyBalanced l ≠ replaceLeaves fullyBalanced r := by
      intro e
      have he := congrArg Horton.leafCount e
      rw [leafCount_replaceLeaves, leafCount_replaceLeaves] at he
      have hlr := eq_of_sum_map_two_pow_eq hnl hnr he
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (PlaneTree.leaves_ne_zero l)
      exact Multiset.disjoint_left.mp hd hx (hlr ▸ hx)
    have := card_leaves_pos l
    have := card_leaves_pos r
    rw [replaceLeaves, symmetryNodesIndex_fork_of_ne hne, hl hnl, hr hnr, PlaneTree.leaves,
      Multiset.card_add]
    omega

private theorem of_mem_weightTrees {n : ℕ} {T : Horton.Shape} (h : T ∈ weightTrees n) :
    Horton.leafCount T = n ∧ symmetryNodesIndex T = n.bitIndices.length - 1 := by
  obtain ⟨top, htop, rfl⟩ := h
  refine ⟨?_, ?_⟩
  · rw [leafCount_replaceLeaves, htop, Multiset.map_coe, Multiset.sum_coe,
      Nat.sum_map_two_pow_bitIndices]
  · have hnd : top.leaves.Nodup := by
      rw [htop]
      exact Multiset.coe_nodup.mpr Nat.bitIndices_nodup
    rw [symmetryNodesIndex_replaceLeaves top hnd, htop, Multiset.coe_card]

private theorem eq_leaf_of_leaves_eq_singleton {t : PlaneTree ℕ} {j : ℕ}
    (h : t.leaves = {j}) : t = .leaf j := by
  induction t with
  | leaf i => exact congrArg PlaneTree.leaf (Multiset.singleton_inj.mp h)
  | node l r _ _ =>
    have := two_le_card_leaves_node l r
    rw [h, Multiset.card_singleton] at this
    omega

private theorem min_aux (T : Horton.Shape) :
    (Horton.leafCount T).bitIndices.length - 1 ≤ symmetryNodesIndex T ∧
    (symmetryNodesIndex T = (Horton.leafCount T).bitIndices.length - 1 →
      T ∈ weightTrees (Horton.leafCount T)) := by
  induction T using shape_induction with
  | leaf =>
    rw [Horton.leafCount_leaf, Nat.bitIndices_one, symmetryNodesIndex_leaf']
    exact ⟨by simp, fun _ => ⟨.leaf 0, rfl, rfl⟩⟩
  | fork S U ihS ihU =>
    have hS := leafCount_pos S
    have hU := leafCount_pos U
    have hwS := one_le_length_bitIndices hS
    have hwU := one_le_length_bitIndices hU
    rw [Horton.leafCount_fork]
    by_cases hSU : S = U
    · subst hSU
      rw [symmetryNodesIndex_fork_self, ← Nat.two_mul, Nat.bitIndices_two_mul, List.length_map]
      refine ⟨by omega, fun h => ?_⟩
      have hw : (Horton.leafCount S).bitIndices.length = 1 := by omega
      obtain ⟨top, htop, hS'⟩ := ihS.2 (by omega)
      obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hw
      have ha : Horton.leafCount S = 2 ^ j := by
        rw [← Nat.sum_map_two_pow_bitIndices (Horton.leafCount S), hj]
        simp
      rw [hj] at htop
      have htop' := eq_leaf_of_leaves_eq_singleton htop
      subst htop'
      refine ⟨.leaf (j + 1), ?_, ?_⟩
      · rw [ha, ← pow_succ', Nat.bitIndices_two_pow]
        rfl
      · rw [← hS']
        rfl
    · rw [symmetryNodesIndex_fork_of_ne hSU]
      have hle := Nat.sum_digits_add_le (by norm_num : 1 < 2) (Horton.leafCount S)
        (Horton.leafCount U)
      rw [digits_sum_eq_length, digits_sum_eq_length, digits_sum_eq_length] at hle
      have hwSU := one_le_length_bitIndices (by omega : 1 ≤ Horton.leafCount S + Horton.leafCount U)
      refine ⟨by omega, fun h => ?_⟩
      obtain ⟨topS, hS₁, hS₂⟩ := ihS.2 (by omega)
      obtain ⟨topU, hU₁, hU₂⟩ := ihU.2 (by omega)
      refine ⟨.node topS topU, ?_, ?_⟩
      · rw [PlaneTree.leaves, hS₁, hU₁, bitIndices_add_of_digits_sum_eq _ _ _ rfl
          (by rw [digits_sum_eq_length, digits_sum_eq_length, digits_sum_eq_length]; omega)]
      · rw [replaceLeaves, hS₂, hU₂]

-- A top tree whose leaves carry the labels of a nonempty list, in order.
private def listTree : ℕ → List ℕ → PlaneTree ℕ
  | i, [] => .leaf i
  | i, j :: l => .node (.leaf i) (listTree j l)

private theorem leaves_listTree (i : ℕ) (l : List ℕ) :
    (listTree i l).leaves = (i :: l : List ℕ) := by
  induction l generalizing i with
  | nil => rfl
  | cons j l ih => rw [listTree, PlaneTree.leaves, ih, PlaneTree.leaves]; simp

/-! ### The least value -/

private theorem min_part (n : ℕ) (hn : 1 ≤ n) :
    IsLeast (symmetryNodesIndex '' {T | Horton.leafCount T = n}) ((Nat.digits 2 n).sum - 1) ∧
      ∀ T, Horton.leafCount T = n →
        (symmetryNodesIndex T = (Nat.digits 2 n).sum - 1 ↔ T ∈ weightTrees n) := by
  rw [digits_sum_eq_length]
  obtain ⟨j, l, hjl⟩ := List.exists_cons_of_ne_nil (bitIndices_ne_nil (by omega : n ≠ 0))
  have hmem : replaceLeaves fullyBalanced (listTree j l) ∈ weightTrees n :=
    ⟨listTree j l, by rw [leaves_listTree, hjl], rfl⟩
  obtain ⟨hc, hs⟩ := of_mem_weightTrees hmem
  refine ⟨⟨⟨_, hc, hs⟩, ?_⟩, fun T hT => ⟨fun h => ?_, fun h => (of_mem_weightTrees h).2⟩⟩
  · rintro _ ⟨T, hT, rfl⟩
    have := (min_aux T).1
    rwa [show Horton.leafCount T = n from hT] at this
  · have := (min_aux T).2
    rw [hT] at this
    exact this h

/-! ### The number of minimal trees -/

private theorem replaceLeaves_swap {α : Type*} (f : α → Horton.Shape) {s t : PlaneTree α}
    (h : PlaneTree.Swap s t) : replaceLeaves f s = replaceLeaves f t := by
  induction h with
  | root l r => exact Horton.fork_comm _ _
  | left r _ ih => exact congrArg (Horton.fork · (replaceLeaves f r)) ih
  | right l _ ih => exact congrArg (Horton.fork (replaceLeaves f l)) ih

-- Two top trees with the same distinct labels whose weight trees have the same shape are related
-- by exchanges of children: the leaf count of a subtree determines the labels below it.
private theorem eqvGen_of_replaceLeaves_eq :
    ∀ s t : PlaneTree ℕ, s.leaves.Nodup → s.leaves = t.leaves →
      replaceLeaves fullyBalanced s = replaceLeaves fullyBalanced t →
        Relation.EqvGen PlaneTree.Swap s t
  | .leaf i, t, _, hl, _ => by
    rw [eq_leaf_of_leaves_eq_singleton hl.symm]
    exact .refl _
  | .node l r, .leaf j, _, hl, _ => by
    have := two_le_card_leaves_node l r
    rw [hl, PlaneTree.leaves, Multiset.card_singleton] at this
    omega
  | .node l r, .node l' r', hn, hl, he => by
    have hn' : (PlaneTree.node l' r').leaves.Nodup := hl ▸ hn
    simp only [PlaneTree.leaves] at hn hn'
    obtain ⟨hnl, hnr, -⟩ := Multiset.nodup_add.mp hn
    obtain ⟨hnl', hnr', -⟩ := Multiset.nodup_add.mp hn'
    have count := fun (x y : PlaneTree ℕ) (e : replaceLeaves fullyBalanced x =
        replaceLeaves fullyBalanced y) => by
      have := congrArg Horton.leafCount e
      rwa [leafCount_replaceLeaves, leafCount_replaceLeaves] at this
    rw [replaceLeaves, replaceLeaves, fork_eq_fork_iff] at he
    rcases he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · have h₁ := eq_of_sum_map_two_pow_eq hnl hnl' (count _ _ e₁)
      have h₂ := eq_of_sum_map_two_pow_eq hnr hnr' (count _ _ e₂)
      exact PlaneTree.eqvGen_swap_node (eqvGen_of_replaceLeaves_eq l l' hnl h₁ e₁)
        (eqvGen_of_replaceLeaves_eq r r' hnr h₂ e₂)
    · have h₁ := eq_of_sum_map_two_pow_eq hnl hnr' (count _ _ e₁)
      have h₂ := eq_of_sum_map_two_pow_eq hnr hnl' (count _ _ e₂)
      exact .trans _ _ _ (PlaneTree.eqvGen_swap_node (eqvGen_of_replaceLeaves_eq l r' hnl h₁ e₁)
        (eqvGen_of_replaceLeaves_eq r l' hnr h₂ e₂)) (.rel _ _ (.root r' l'))

-- The minimal trees are the weight trees; replacing the leaves of a leaf-labelled tree on the
-- positions of the ones in the binary expansion of `n` by fully balanced trees is a bijection from
-- `RootedBinaryTree` on those positions onto them, whose number is `nat_card_rootedBinaryTree`.
private theorem count_part (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {T : Horton.Shape // Horton.leafCount T = n ∧
        ∀ T' : Horton.Shape, Horton.leafCount T' = n →
          symmetryNodesIndex T ≤ symmetryNodesIndex T'} =
      (2 * (Nat.digits 2 n).sum - 3)‼ := by
  obtain ⟨⟨⟨T₀, hT₀, hs₀⟩, hlow⟩, hchar⟩ := min_part n hn
  set E : Finset ℕ := n.bitIndices.toFinset with hEdef
  have hE : E.val = (n.bitIndices : Multiset ℕ) := by
    rw [hEdef, List.toFinset_val, List.Nodup.dedup Nat.bitIndices_nodup]
  have hcard : E.card = (Nat.digits 2 n).sum := by
    rw [digits_sum_eq_length, hEdef, List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  have hEne : E.Nonempty := by
    rw [← Finset.card_pos, hcard, digits_sum_eq_length]
    exact one_le_length_bitIndices hn
  -- Each leaf-labelled tree on the label set `E` is the top tree of one minimal tree.
  let φ : RootedBinaryTree E → Horton.Shape :=
    RootedBinaryTree.lift (replaceLeaves fullyBalanced) (replaceLeaves_swap _)
  have hφ : ∀ t, Horton.leafCount (φ t) = n ∧
      ∀ T' : Horton.Shape, Horton.leafCount T' = n →
        symmetryNodesIndex (φ t) ≤ symmetryNodesIndex T' := by
    intro t
    induction t using Quotient.ind with | _ s =>
    have hw : replaceLeaves fullyBalanced s.val ∈ weightTrees n := ⟨s.val, by rw [s.2, hE], rfl⟩
    have hT := (hchar _ (of_mem_weightTrees hw).1).2 hw
    refine ⟨(of_mem_weightTrees hw).1, fun T' hT' => ?_⟩
    change symmetryNodesIndex (replaceLeaves fullyBalanced s.val) ≤ _
    rw [hT]
    exact hlow ⟨T', hT', rfl⟩
  let f : RootedBinaryTree E → {T : Horton.Shape // Horton.leafCount T = n ∧
      ∀ T' : Horton.Shape, Horton.leafCount T' = n →
        symmetryNodesIndex T ≤ symmetryNodesIndex T'} := fun t => ⟨φ t, hφ t⟩
  have hf : Function.Bijective f := by
    refine ⟨fun t₁ t₂ h => ?_, fun ⟨T, hT, hmin⟩ => ?_⟩
    · induction t₁ using Quotient.ind with | _ s₁ =>
      induction t₂ using Quotient.ind with | _ s₂ =>
      have he : replaceLeaves fullyBalanced s₁.val = replaceLeaves fullyBalanced s₂.val :=
        congrArg Subtype.val h
      apply Quotient.sound
      exact eqvGen_of_replaceLeaves_eq s₁.val s₂.val (by rw [s₁.2]; exact E.nodup)
        (by rw [s₁.2, s₂.2]) he
    · have hle := hmin T₀ hT₀
      have hge := hlow ⟨T, hT, rfl⟩
      obtain ⟨top, htop, rfl⟩ := (hchar T hT).1 (le_antisymm (hs₀ ▸ hle) hge)
      exact ⟨⟦⟨top, by rw [htop, hE]⟩⟧, rfl⟩
  rw [← Nat.card_eq_of_bijective f hf, nat_card_rootedBinaryTree E hEne, hcard]

/-! ### Index zero -/

private theorem symmetryNodesIndex_eq_zero_iff (T : Horton.Shape) :
    symmetryNodesIndex T = 0 ↔ ∃ k, Horton.leafCount T = 2 ^ k ∧ T = fullyBalanced k := by
  constructor
  · intro h
    have hw := one_le_length_bitIndices (leafCount_pos T)
    have hlow := (min_aux T).1
    obtain ⟨top, htop, hT⟩ := (min_aux T).2 (by omega)
    have hw1 : (Horton.leafCount T).bitIndices.length = 1 := by omega
    obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hw1
    rw [hj] at htop
    have htop' := eq_leaf_of_leaves_eq_singleton htop
    subst htop'
    refine ⟨j, ?_, hT.symm⟩
    rw [← Nat.sum_map_two_pow_bitIndices (Horton.leafCount T), hj]
    simp
  · rintro ⟨k, -, rfl⟩
    exact symmetryNodesIndex_fullyBalanced k

private theorem minimal_iff_eq_fullyBalanced (k : ℕ) (T : Horton.Shape)
    (hT : Horton.leafCount T = 2 ^ k) :
    (∀ T' : Horton.Shape, Horton.leafCount T' = 2 ^ k →
      symmetryNodesIndex T ≤ symmetryNodesIndex T') ↔ T = fullyBalanced k := by
  constructor
  · intro h
    have h0 : symmetryNodesIndex T = 0 := by
      have := h _ (leafCount_fullyBalanced k)
      rw [symmetryNodesIndex_fullyBalanced] at this
      omega
    obtain ⟨j, hj, rfl⟩ := (symmetryNodesIndex_eq_zero_iff T).mp h0
    rw [Nat.pow_right_injective (le_refl 2) (hj.symm.trans hT)]
  · rintro rfl T' -
    rw [symmetryNodesIndex_fullyBalanced]
    exact Nat.zero_le _

/-! ### Extremal values -/

/-- **Extremal values of the symmetry nodes index** (Kersting and Fischer). Rooted binary trees here
are taken up to isomorphism, without leaf labels and with unordered children. For a tree $T$ with
$n$ leaves, an internal vertex is a symmetry node when its two maximal pendant subtrees have the
same shape, $s(T)$ is the number of symmetry nodes, and $\mathrm{SNI}(T) = (n - 1) - s(T)$ is the
symmetry nodes index, the number of internal vertices that are not symmetry nodes. Write
$(T_a, T_b)$ for the tree whose root has the pendant subtrees $T_a$ and $T_b$; $\mathrm{wt}(n)$ for
the binary weight of $n$, the number of ones in its binary expansion $n = \sum_i n_i 2^i$;
$T^{\mathrm{cat}}_n$ for the caterpillar with $n \ge 1$ leaves, obtained from the one-leaf tree by
$n - 1$ times joining the tree built so far and a new leaf at a new root, in which every internal
vertex has a leaf as a child (the source defines it, for $n \ge 2$, as the unique tree with $n$
leaves and only one cherry, a pair of leaves with a common parent); $T^{\mathrm{fb}}_k$ for the
fully balanced tree of height $k$, with $2^k$ leaves, each at distance $k$ from the root; and
$\mathcal{T}_n$ for the set of rooted binary weight trees for $n$, the trees obtained from a rooted
binary tree with $\mathrm{wt}(n)$ leaves by replacing its leaves, in any order, by the trees
$T^{\mathrm{fb}}_i$ for the $i$ with $n_i = 1$, each used once.

* *Recursion.* $\mathrm{SNI}((T_a, T_b)) = \mathrm{SNI}(T_a) + \mathrm{SNI}(T_b) + \delta$, where
  $\delta = 0$ when $T_a$ and $T_b$ have the same shape, that is, when the root is a symmetry node,
  and $\delta = 1$ otherwise.
* *Greatest value.* For every $n \ge 2$, the greatest value of $\mathrm{SNI}$ on the trees with $n$
  leaves is $n - 2$, and a tree with $n$ leaves attains it exactly when it is $T^{\mathrm{cat}}_n$.
* *Least value.* For every $n \ge 1$, the least value of $\mathrm{SNI}$ on the trees with $n$ leaves
  is $\mathrm{wt}(n) - 1$, and a tree with $n$ leaves attains it exactly when it belongs to
  $\mathcal{T}_n$.
* *Number of minimal trees.* For every $n \ge 1$, the number of trees with $n$ leaves that attain
  the least value of $\mathrm{SNI}$ on the trees with $n$ leaves is $(2\,\mathrm{wt}(n) - 3)!!$, the
  product of the odd numbers from $1$ to $2\,\mathrm{wt}(n) - 3$; this is $1$ when
  $\mathrm{wt}(n) = 1$, where natural-number subtraction gives $2 - 3 = 0$ and $0!! = 1$.
* *Fully balanced trees.* A tree $T$ has $\mathrm{SNI}(T) = 0$, that is, all its internal vertices
  are symmetry nodes, exactly when $T = T^{\mathrm{fb}}_k$ for some $k$, and then $T$ has $2^k$
  leaves. For every $k \ge 0$, a tree with $2^k$ leaves attains the least value of $\mathrm{SNI}$ on
  the trees with $2^k$ leaves exactly when it is $T^{\mathrm{fb}}_k$.

Source: [S. J. Kersting and M. Fischer, *Measuring tree balance using symmetry nodes -- a new
balance index and its extremal properties* (Lemma 3.2 and Theorem 3.3, p. 5; Definition 3.4 and
Theorem 3.5, p. 6; Theorem 3.9, p. 9; the caterpillar and the fully balanced trees: Section 2,
p. 4, and the remark after Theorem 3.9, p. 9)][kersting2021symmetrynodes]. -/
public theorem symmetryNodesIndex_extremal :
    (∀ S T : Horton.Shape, S = T →
      symmetryNodesIndex (Horton.fork S T) = symmetryNodesIndex S + symmetryNodesIndex T) ∧
    (∀ S T : Horton.Shape, S ≠ T →
      symmetryNodesIndex (Horton.fork S T) = symmetryNodesIndex S + symmetryNodesIndex T + 1) ∧
    (∀ n : ℕ, 2 ≤ n →
      IsGreatest (symmetryNodesIndex '' {T | Horton.leafCount T = n}) (n - 2) ∧
        ∀ T : Horton.Shape, Horton.leafCount T = n →
          (symmetryNodesIndex T = n - 2 ↔ T = (Horton.fork Horton.leaf)^[n - 1] Horton.leaf)) ∧
    (∀ n : ℕ, 1 ≤ n →
      IsLeast (symmetryNodesIndex '' {T | Horton.leafCount T = n}) ((Nat.digits 2 n).sum - 1) ∧
        ∀ T : Horton.Shape, Horton.leafCount T = n →
          (symmetryNodesIndex T = (Nat.digits 2 n).sum - 1 ↔ T ∈ weightTrees n)) ∧
    (∀ n : ℕ, 1 ≤ n →
      Nat.card {T : Horton.Shape // Horton.leafCount T = n ∧
          ∀ T' : Horton.Shape, Horton.leafCount T' = n →
            symmetryNodesIndex T ≤ symmetryNodesIndex T'} =
        (2 * (Nat.digits 2 n).sum - 3)‼) ∧
    (∀ T : Horton.Shape,
      symmetryNodesIndex T = 0 ↔ ∃ k : ℕ, Horton.leafCount T = 2 ^ k ∧ T = fullyBalanced k) ∧
    (∀ (k : ℕ) (T : Horton.Shape), Horton.leafCount T = 2 ^ k →
      ((∀ T' : Horton.Shape, Horton.leafCount T' = 2 ^ k →
          symmetryNodesIndex T ≤ symmetryNodesIndex T') ↔ T = fullyBalanced k)) :=
  ⟨fun S _ h => h ▸ symmetryNodesIndex_fork_self S, fun _ _ h => symmetryNodesIndex_fork_of_ne h,
    max_part, min_part, count_part, symmetryNodesIndex_eq_zero_iff, minimal_iff_eq_fullyBalanced⟩

/-! ### Input and output of a program computing the index -/

namespace Cost

/-- **The edges of a drawing in preorder.** Let $t$ be a planar rooted binary tree without leaf
labels, with its vertices numbered in preorder from $o$: the root gets $o$, the vertices of its
left subtree follow, numbered in preorder from $o + 1$, and then those of its right subtree; the
right child of the root gets the number $o + 2m$, where $m$ is the number of leaves of the left
subtree. This is the list of the edges of $t$, each as the pair of the numbers of its upper end
(the parent) and of its lower end (the child): the edge from the root to its left child, the edges
of the left subtree, the edge from the root to its right child and the edges of the right subtree.
A drawing with $n$ leaves has $2n - 2$ edges, and the entry of index $e$ is the edge into the
vertex numbered $o + 1 + e$. A one-leaf drawing has no edge.

Source: derived here. -/
@[expose] public def preorderEdges : PlaneTree Unit → ℕ → List (ℕ × ℕ)
  | .leaf _, _ => []
  | .node l r, o => (o, o + 1) :: preorderEdges l (o + 1) ++
      (o, o + 2 * l.leaves.card) :: preorderEdges r (o + 2 * l.leaves.card)

/-- **Input of a program computing the symmetry nodes index.** Let $t$ be a planar rooted binary
tree without leaf labels with $n$ leaves, and number its $2n - 1$ vertices $1, \dots, 2n - 1$ in
preorder, as `preorderEdges t 1` does: the root gets $1$, the vertices of its left subtree follow
in preorder, and then those of its right subtree. The memory of the unit-cost real RAM holds $n$ at
word $0$ and, for each $e$ with $0 \le e < 2n - 2$, the edge into the vertex numbered $e + 2$: the
number of its upper end (the parent) at word $2e + 1$ and the number of its lower end (the child)
at word $2e + 2$. A one-leaf drawing has no edge. Every other word holds $0$; in particular the
memory holds no depths, no subtree sizes and no labels of shapes. This is the input of Algorithm 1
of the source, the number of leaves and the edge matrix of the tree with its vertices numbered
$1, \dots, 2n - 1$, with the vertices numbered in preorder and the edges in the order of their
lower ends.

Source: [S. J. Kersting and M. Fischer, *Measuring tree balance using symmetry nodes -- a new
balance index and its extremal properties* (Appendix, Algorithm 1,
p. 18)][kersting2021symmetrynodes]; the preorder numbering and the order of the edges are derived
here. -/
@[expose] public noncomputable def input (t : PlaneTree Unit) : ℕ → ℝ
  | 0 => t.leaves.card
  | a + 1 => match (preorderEdges t 1)[a / 2]? with
    | some (u, v) => if a % 2 = 0 then u else v
    | none => 0

/-- **Output of a program computing the symmetry nodes index.** A rooted binary tree here is taken
up to isomorphism, without leaf labels and with unordered children, and its symmetry nodes index
is the number of its internal vertices whose two maximal pendant subtrees do not have the same
shape. A final memory of the unit-cost real RAM is an output for the planar rooted binary tree $t$
without leaf labels when its word $0$ holds the symmetry nodes index $\mathrm{SNI}(T)$ of the tree
$T$ that $t$ draws.

Source: derived here. -/
@[expose] public def Outputs (t : PlaneTree Unit) (mem : ℕ → ℝ) : Prop :=
  mem 0 = symmetryNodesIndex (Horton.shape t)

-- A program that computes the index within `C n` instructions on every drawing with `n` leaves
-- reads or writes at most `3 C n` memory words on it: the time half of the target
-- `symmetryNodesIndex_linear_time_and_space` gives the whole target, with `D = 3 C`.
open Cslib.Computability in
public theorem linear_time_and_space_of_linear_time
    (h : ∃ (code : List RealExpRAM.Instruction) (C : ℕ), ∀ (n : ℕ) (t : PlaneTree Unit),
      t.leaves.card = n → ∃ mem, RealExpRAM.run code (C * n) 0 (input t) = some mem ∧
        Outputs t mem) :
    ∃ (code : List RealExpRAM.Instruction) (C D : ℕ), ∀ (n : ℕ) (t : PlaneTree Unit),
      t.leaves.card = n →
        (∃ mem, RealExpRAM.run code (C * n) 0 (input t) = some mem ∧ Outputs t mem) ∧
        (RealExpRAM.usedWords code (C * n) 0 (input t)).card ≤ D * n := by
  obtain ⟨code, C, hC⟩ := h
  refine ⟨code, C, 3 * C, fun n t ht => ⟨hC n t ht, ?_⟩⟩
  calc (RealExpRAM.usedWords code (C * n) 0 (input t)).card ≤ 3 * (C * n) :=
        RealExpRAM.card_usedWords_le code (C * n) 0 (input t)
    _ = 3 * C * n := (Nat.mul_assoc 3 C n).symm

end Cost

end Domains.Biology.Phylogenetics.SymmetryNodesIndex
