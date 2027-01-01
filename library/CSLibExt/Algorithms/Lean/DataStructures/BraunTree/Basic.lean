/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`src/HOL/Data_Structures/Braun_Tree.thy` (Isabelle distribution):
Copyright (c) 1986-2026, University of Cambridge, Technische
Universitaet Muenchen, and contributors. All rights reserved.
Licensed under the BSD license of the Isabelle distribution.
Authors: Tobias Nipkow
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Tree.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Order.MinMax
import Mathlib.Tactic.NormNum

/-!
# Braun trees: shape, completeness, and height bounds

Mathlib's binary trees (`BinaryTree`), their `numNodes` / `height` /
`minHeight`, the Braun invariant (`braun`), almost-completeness
(`acomplete`), and completeness (`complete`), with the height /
`numNodes` / logarithm bounds that the array implementation rests on.

Contents: the `braun` and `acomplete` predicates, their height /
`numNodes` / logarithm bounds, `complete` with its characterisations and
optimality result, `lh`, and `braun_height_children`. `Balance` uses
the existing `BinarySearchTree.inorder` traversal.

## Carrier

The carrier is Mathlib's `BinaryTree`, with `numNodes` and `height`
as its recursions (`|t|`, `h t`) and `height_le_numNodes` as the
height bound. `Leaf` and `Node l x r` are match-pattern abbreviations
for `BinaryTree.nil` and `BinaryTree.node x l r`, so definitions and
proofs keep the book's children-first syntax without converting
trees; inductions use the constructor case names `nil` / `node`.

## Reference

Tobias Nipkow (ed.), *Functional Data Structures and Algorithms*
(ACM Books, 2025; text version of July 27, 2026). The same
development is formalised in Isabelle in the Isabelle
distribution's `HOL-Data_Structures` theories (`Braun_Tree.thy`,
`Balance.thy`).

## Deviations

`acomplete` is the recursive (height, `minHeight`) characterisation;
the book's `h t ≤ mh t + 1` definition is proved equivalent
(`acomplete_iff`). `complete` is `Prop`-valued (the book has it
`bool`-valued).
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace BraunTree

variable {α : Type u}

open BinaryTree

/-- `Leaf`, the empty tree: a match-pattern abbreviation for
    `BinaryTree.nil`, so the book's `⟨⟩` keeps its syntax. -/
@[match_pattern]
abbrev Leaf : BinaryTree α := BinaryTree.nil

/-- `Node l x r`, the book's `⟨l; x; r⟩`: a match-pattern abbreviation
    for `BinaryTree.node x l r` (children first), so definitions and
    proofs keep the book's argument order on Mathlib's carrier. -/
@[match_pattern]
abbrev Node (l : BinaryTree α) (x : α) (r : BinaryTree α) : BinaryTree α :=
  BinaryTree.node x l r

/-- `minHeight t` = length of the shortest root-to-leaf path (`mh t`). -/
def minHeight : BinaryTree α → ℕ
  | .nil => 0
  | .node _ l r => min (minHeight l) (minHeight r) + 1

/-- `minHeight Leaf = 0`. -/
@[simp] theorem minHeight_leaf : minHeight (Leaf : BinaryTree α) = 0 := rfl

/-- `minHeight (Node l x r) = min (minHeight l) (minHeight r) + 1`. -/
@[simp] theorem minHeight_node (l : BinaryTree α) (x : α) (r : BinaryTree α) :
    minHeight (Node l x r) = min (minHeight l) (minHeight r) + 1 := rfl

/-- `braun t`: `t` is a Braun tree. `Leaf` is Braun; a node is Braun
when its children are Braun and their sizes satisfy
`numNodes l = numNodes r ∨ numNodes l = numNodes r + 1` (the left child has as many
elements as the right, or one more). -/
def braun : BinaryTree α → Prop
  | nil => True
  | node _ l r =>
      (numNodes l = numNodes r ∨ numNodes l = numNodes r + 1) ∧ braun l ∧ braun r

/-- `acomplete t`: `t` is almost complete. At every node, the two children
are almost complete and one of: the heights are equal; the left child is
one taller and the right child is perfect (`minHeight r = height r`);
the right child is one taller and the left child is perfect. This is the
(height, minHeight) characterisation of "all leaves lie at the two
deepest levels". -/
def acomplete : BinaryTree α → Prop
  | nil => True
  | node _ l r =>
      acomplete l ∧ acomplete r ∧
        ((height l = height r) ∨
         (height l = height r + 1 ∧ minHeight r = height r) ∨
         (height r = height l + 1 ∧ minHeight l = height l))

/-- `braun Leaf`. -/
theorem braun_leaf : braun (Leaf : BinaryTree α) := trivial

/-- `acomplete Leaf`. -/
theorem acomplete_leaf : acomplete (Leaf : BinaryTree α) := trivial

/-- A node is Braun iff both children are Braun and the left has the same
    number of nodes as the right or one more. -/
theorem braun_node {l r : BinaryTree α} {x : α} :
    braun (Node l x r) ↔
      (numNodes l = numNodes r ∨ numNodes l = numNodes r + 1) ∧ braun l ∧ braun r :=
  Iff.rfl

/-- A node is almost complete iff both children are almost complete and
    either their heights agree, or one is exactly one taller and the shorter
    has equal minimum and maximum height. -/
theorem acomplete_node {l r : BinaryTree α} {x : α} :
    acomplete (Node l x r) ↔
      acomplete l ∧ acomplete r ∧
        ((height l = height r) ∨
         (height l = height r + 1 ∧ minHeight r = height r) ∨
         (height r = height l + 1 ∧ minHeight l = height l)) :=
  Iff.rfl

/-- `numNodes t = 0 ↔ t = Leaf`. -/
theorem numNodes_eq_zero_iff {t : BinaryTree α} : numNodes t = 0 ↔ t = Leaf := by
  cases t with
  | nil => simp
  | node _ l r => simp [numNodes]


/-- `height t = 0 ↔ t = Leaf`. -/
theorem height_eq_zero_iff {t : BinaryTree α} : height t = 0 ↔ t = Leaf := by
  cases t with
  | nil => simp
  | node _ l r =>
    constructor
    · intro h; simp only [height] at h; omega
    · intro h; nomatch h

/-- `minHeight t ≤ height t`. -/
theorem minHeight_le_height {t : BinaryTree α} : minHeight t ≤ height t := by
  induction t with
  | nil => simp
  | node x l r ihl ihr => simp only [minHeight_node, height]; omega

private theorem two_pow_max_succ (a b : ℕ) : 2 ^ (max a b + 1) = 2 * max (2 ^ a) (2 ^ b) := by
  rw [pow_succ', (pow_right_mono₀ (one_le_two : 1 ≤ 2)).map_max]

private theorem two_pow_min_succ (a b : ℕ) : 2 ^ (min a b + 1) = 2 * min (2 ^ a) (2 ^ b) := by
  rw [pow_succ', (pow_right_mono₀ (one_le_two : 1 ≤ 2)).map_min]

/-- A perfect tree (`minHeight = height`) has `2 ^ height` leaves. -/
theorem perfect_size {t : BinaryTree α} (h : minHeight t = height t) :
    numNodes t + 1 = 2 ^ height t := by
  induction t with
  | nil => rfl
  | node x l r ihl ihr =>
    simp only [minHeight_node, height] at h
    have := minHeight_le_height (t := l)
    have := minHeight_le_height (t := r)
    have hl := ihl (by omega)
    have hr := ihr (by omega)
    rw [show height r = height l by omega] at hr
    simp only [numNodes, height, two_pow_max_succ, show height r = height l by omega]
    omega

/-- For an almost-complete tree, `minHeight` and `height` differ by at most one. -/
theorem acomplete_minHeight_le_height {t : BinaryTree α} (h : acomplete t) :
    minHeight t ≤ height t ∧ height t ≤ minHeight t + 1 := by
  induction t with
  | nil => simp
  | node x l r ihl ihr =>
    obtain ⟨hcl, hcr, hh⟩ := h
    have := ihl hcl
    have := ihr hcr
    simp only [height, minHeight_node]
    omega

/-- Converse direction of the book's Chapter 4 definition of `acomplete`:
`h t ≤ mh t + 1` implies `acomplete t`. The proof uses that the bound is
inherited by children (from the parent's bound), and that the heights of
siblings differ by at most one: a child whose height lagged by two would
force `mh` above `h`, contradicting `minHeight_le_height`. -/
theorem acomplete_of_height_le {t : BinaryTree α} (h : height t ≤ minHeight t + 1) :
    acomplete t := by
  induction t with
  | nil => trivial
  | node x l r ihl ihr =>
    simp only [height, minHeight_node] at h
    have := minHeight_le_height (t := l)
    have := minHeight_le_height (t := r)
    exact ⟨ihl (by omega), ihr (by omega), by omega⟩

/-- The book's Chapter 4 definition of almost-completeness: `acomplete t`
is `h t ≤ mh t + 1`. Our `acomplete` is the recursive (height, min-height)
characterisation at every node, which is equivalent (the bound is inherited
by children, and siblings' heights differ by at most one). -/
theorem acomplete_iff {t : BinaryTree α} :
    acomplete t ↔ height t ≤ minHeight t + 1 :=
  ⟨fun h => (acomplete_minHeight_le_height h).2, acomplete_of_height_le⟩

/-- Every tree has at most `2 ^ height - 1` elements. -/
theorem numNodes_add_one_le_pow_height {t : BinaryTree α} : numNodes t + 1 ≤ 2 ^ height t := by
  induction t with
  | nil => simp
  | node x l r ihl ihr => simp only [numNodes, height, two_pow_max_succ]; omega

/-- Every tree has at least `2 ^ minHeight - 1` elements. -/
theorem pow_minHeight_le_numNodes_add_one {t : BinaryTree α} :
    2 ^ minHeight t ≤ numNodes t + 1 := by
  induction t with
  | nil => simp
  | node x l r ihl ihr => simp only [minHeight_node, numNodes, two_pow_min_succ]; omega

/-- A tree with the maximal numNodes is perfect: maximal numNodes forces
`minHeight t = height t`. -/
theorem perfect_complete {t : BinaryTree α}
    (hp : numNodes t + 1 = 2 ^ height t) : minHeight t = height t := by
  induction t with
  | nil => rfl
  | node x l r ihl ihr =>
    have := numNodes_add_one_le_pow_height (t := l)
    have := numNodes_add_one_le_pow_height (t := r)
    simp only [numNodes, height, two_pow_max_succ] at hp
    have hh : height l = height r := Nat.pow_right_injective le_rfl (by simp only; omega)
    simp only [minHeight_node, height, ihl (by omega), ihr (by omega), hh, min_self, max_self]

-- For a nonempty tree `2 ^ height t` is even, so there `2 ^ height t ≤ 2 * numNodes t`.
private theorem acomplete_pow_height_le {t : BinaryTree α} (h : acomplete t) :
    2 ^ height t ≤ 2 * numNodes t + 1 := by
  induction t with
  | nil => simp
  | node x l r ihl ihr =>
    obtain ⟨hcl, hcr, hh⟩ := h
    have h1 := ihl hcl
    have h2 := ihr hcr
    simp only [numNodes, height, two_pow_max_succ]
    rcases hh with hh | ⟨hh, hm⟩ | ⟨hh, hm⟩
    · rw [hh] at h1 ⊢
      omega
    · have := perfect_size hm
      rw [hh, pow_succ] at h1 ⊢
      omega
    · have := perfect_size hm
      rw [hh, pow_succ] at h2 ⊢
      omega

/-- **Lemma 4.6** (Chapter 4): almost-complete trees have optimal height:
among all trees with at least as many nodes, an almost-complete one is
shortest. (The book's extra step `h s ≠ mh s` is unnecessary: `mh s < h t`
and `h s ≤ mh s + 1` already give `h s ≤ h t`.) -/
theorem acomplete_height_optimal {s t : BinaryTree α} (hs : acomplete s)
    (hle : numNodes s ≤ numNodes t) : height s ≤ height t := by
  have h1 := acomplete_pow_height_le hs
  have h2 := numNodes_add_one_le_pow_height (t := t)
  exact Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_right one_lt_two).1 (by rw [pow_succ]; omega))

/-- Sharp lower bound for almost-complete trees: a non-empty
almost-complete tree of height `h` has at least `2 ^ (h - 1)` nodes. -/
theorem acomplete_size_sharp {t : BinaryTree α} (h : acomplete t) (hne : t ≠ Leaf) :
    2 ^ (height t - 1) ≤ numNodes t := by
  have := acomplete_pow_height_le h
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mt height_eq_zero_iff.1 hne)
  rw [hk, Nat.succ_eq_add_one, pow_succ] at this
  rw [hk, Nat.succ_sub_one]
  omega

/-- Lemma 11.1. `acomplete l ∧ acomplete r ∧ |l| = |r| + 1 ⟹ acomplete ⟨l; x; r⟩`. -/
theorem acomplete_node_of_size {l r : BinaryTree α} {x : α}
    (hcl : acomplete l) (hcr : acomplete r) (hsz : numNodes l = numNodes r + 1) :
    acomplete (Node l x r) := by
  have h1 := acomplete_pow_height_le hcl
  have h2 := numNodes_add_one_le_pow_height (t := r)
  have h3 := acomplete_height_optimal hcr (t := l) (by omega)
  have h4 : height l < height r + 2 :=
    (Nat.pow_lt_pow_iff_right one_lt_two).1 (by
      have := Nat.one_le_two_pow (n := height r)
      rw [pow_add]
      omega)
  refine ⟨hcl, hcr, ?_⟩
  rcases (show height l = height r ∨ height l = height r + 1 by omega) with hh | hh
  · exact Or.inl hh
  · rw [hh, pow_succ] at h1
    exact Or.inr (Or.inl ⟨hh, perfect_complete (by omega)⟩)

/-- Lemma 11.2. `braun t ⟹ acomplete t`. -/
theorem braun_acomplete {t : BinaryTree α} (h : braun t) : acomplete t := by
  induction t with
  | nil => exact acomplete_leaf
  | node x l r ihl ihr =>
    obtain ⟨hsz | hsz, hbl, hbr⟩ := h
    · exact ⟨ihl hbl, ihr hbr, Or.inl ((acomplete_height_optimal (ihl hbl) hsz.le).antisymm
        (acomplete_height_optimal (ihr hbr) hsz.ge))⟩
    · exact acomplete_node_of_size (ihl hbl) (ihr hbr) hsz

/-- **Lemma 4.8** (Chapter 4): for an almost-complete tree, the minimal
height is `⌊log₂ (|t| + 1)⌋`. If the tree is perfect (`mh = h`) then
`|t| + 1 = 2 ^ h`, so the logarithm is `h`; otherwise `mh = h - 1` and
`2 ^ (h - 1) < |t| + 1 < 2 ^ h`, so the logarithm is `h - 1` (the strict
upper bound excludes perfection via `perfect_complete`). -/
theorem acomplete_minHeight_log {t : BinaryTree α} (h : acomplete t) :
    minHeight t = Nat.log2 (numNodes t + 1) := by
  refine ((Nat.log2_eq_iff (Nat.succ_ne_zero _)).2 ⟨pow_minHeight_le_numNodes_add_one, ?_⟩).symm
  have h1 := numNodes_add_one_le_pow_height (t := t)
  rcases (show height t = minHeight t ∨ height t = minHeight t + 1 by
    have := acomplete_minHeight_le_height h; omega) with hh | hh
  · rw [hh] at h1
    exact h1.trans_lt (Nat.pow_lt_pow_succ one_lt_two)
  · rw [← hh]
    exact h1.lt_of_ne fun he => by have := perfect_complete he; omega

/-- Braun trees of the same numNodes have the same height and min-height. -/
theorem braun_height_minHeight_unique {t t' : BinaryTree α}
    (ht : braun t) (ht' : braun t') (hsz : numNodes t = numNodes t') :
    height t = height t' ∧ minHeight t = minHeight t' := by
  have h := braun_acomplete ht
  have h' := braun_acomplete ht'
  exact ⟨(acomplete_height_optimal h hsz.le).antisymm (acomplete_height_optimal h' hsz.ge),
    by rw [acomplete_minHeight_log h, acomplete_minHeight_log h', hsz]⟩

/-- Exercise 11.1, key inequality (cf. `height_size_braun` in
`Priority_Queue_Braun.thy`): `2 ^ height t ≤ 2 * numNodes t + 1` for Braun
trees. The full equality form of Exercise 11.1 is `braun_height_log`
below (Lemma 4.7, via `acomplete_height_log`, since Braun trees are
almost complete). -/
theorem braun_height_bound {t : BinaryTree α} (h : braun t) :
    2 ^ height t ≤ 2 * numNodes t + 1 :=
  acomplete_pow_height_le (braun_acomplete h)

/-- **Lemma 4.7** (Chapter 4): for a non-empty almost-complete tree, the
height is `⌊log₂ |t|⌋ + 1`, i.e. the book's `⌈log₂ (|t| + 1)⌉`. Proved
from the two-sided numNodes bounds `2 ^ (h - 1) ≤ |t|`
(`acomplete_size_sharp`) and `|t| + 1 ≤ 2 ^ h` (`numNodes_add_one_le_pow_height`),
via `Nat.log2_eq_iff`. -/
theorem acomplete_height_log {t : BinaryTree α} (h : acomplete t) (hne : t ≠ Leaf) :
    height t = Nat.log2 (numNodes t) + 1 := by
  have hpos := Nat.pos_of_ne_zero (mt height_eq_zero_iff.1 hne)
  have := numNodes_add_one_le_pow_height (t := t)
  rw [(Nat.log2_eq_iff (mt numNodes_eq_zero_iff.1 hne)).2 ⟨acomplete_size_sharp h hne,
    by rw [Nat.sub_add_cancel hpos]; omega⟩, Nat.sub_add_cancel hpos]

/-- **Exercise 11.1**, full statement: for a non-empty Braun tree, the height is
`⌊log₂ |t|⌋ + 1`, i.e. the book's `⌈log₂ (|t| + 1)⌉` (for `|t| ≥ 1`,
`⌈log₂ (|t| + 1)⌉ = ⌊log₂ |t|⌋ + 1`). This is Lemma 4.7, since Braun
trees are almost complete. -/
theorem braun_height_log {t : BinaryTree α} (h : braun t) (hne : t ≠ Leaf) :
    height t = Nat.log2 (numNodes t) + 1 :=
  acomplete_height_log (braun_acomplete h) hne

/-- Exercise 11.3. For a Braun node, the left height is the right height
or one more: `braun ⟨l; x; r⟩ ⟹ h l = h r ∨ h l = h r + 1`. -/
theorem braun_height_children {l r : BinaryTree α} {x : α} (h : braun (Node l x r)) :
    height l = height r ∨ height l = height r + 1 := by
  have := acomplete_height_optimal (braun_acomplete h.2.2) (t := l) (by have := h.1; omega)
  have := (braun_acomplete h).2.2
  omega

/-- Exercise 11.2. `lh t` = length of the left spine of `t`. -/
def lh : BinaryTree α → ℕ
  | nil => 0
  | node _ l _ => lh l + 1

/-- Exercise 11.2. The left height of a Braun tree equals its height. -/
theorem braun_lh_eq_height {t : BinaryTree α} (h : braun t) : lh t = height t := by
  induction t with
  | nil => rfl
  | node x l r ihl ihr =>
    have := braun_height_children h
    simp only [lh, height, ihl h.2.1]
    omega

/-- `complete t`: all leaves at the same depth. `Leaf` is complete;
a node is complete when its children have equal height and are both
complete. -/
def complete : BinaryTree α → Prop
  | nil => True
  | node _ l r => height l = height r ∧ complete l ∧ complete r

/-- Completeness at a node is equal heights plus complete children. -/
theorem complete_node {l r : BinaryTree α} {x : α} :
    complete (Node l x r) ↔
      height l = height r ∧ complete l ∧ complete r :=
  Iff.rfl

/-- **Lemma 4.1** (Chapter 4): a complete tree has `mh t = h t`. -/
theorem complete_minHeight_eq_height {t : BinaryTree α} (h : complete t) :
    minHeight t = height t := by
  induction t with
  | nil => rfl
  | node x l r ihl ihr =>
    simp only [minHeight_node, height, ihl h.2.1, ihr h.2.2, h.1, min_self, max_self]

/-- `complete t ↔ minHeight t = height t` (the converse of Lemma 4.1:
equal min-height and height means all leaves are at the same depth). -/
theorem complete_iff_minHeight_eq_height {t : BinaryTree α} :
    complete t ↔ minHeight t = height t := by
  refine ⟨complete_minHeight_eq_height, fun h => ?_⟩
  induction t with
  | nil => trivial
  | node x l r ihl ihr =>
    have := minHeight_le_height (t := l)
    have := minHeight_le_height (t := r)
    simp only [minHeight_node, height] at h
    exact ⟨by omega, ihl (by omega), ihr (by omega)⟩

/-- **Lemma 4.2** (Chapter 4): a complete tree has `|t| + 1 = 2 ^ h t`. -/
theorem complete_size {t : BinaryTree α} (h : complete t) : numNodes t + 1 = 2 ^ height t :=
  perfect_size (complete_minHeight_eq_height h)

/-- **Lemma 4.3** (Chapter 4): an incomplete tree has `|t| + 1 < 2 ^ h t`. -/
theorem not_complete_size_lt {t : BinaryTree α} (h : ¬ complete t) :
    numNodes t + 1 < 2 ^ height t :=
  numNodes_add_one_le_pow_height.lt_of_ne fun he =>
    h (complete_iff_minHeight_eq_height.2 (perfect_complete he))

/-- **Lemma 4.4** (Chapter 4): an incomplete tree has `2 ^ mh t < |t| + 1`. -/
theorem not_complete_pow_minHeight_lt {t : BinaryTree α} (h : ¬ complete t) :
    2 ^ minHeight t < numNodes t + 1 := by
  refine pow_minHeight_le_numNodes_add_one.lt_of_ne fun he =>
    h (complete_iff_minHeight_eq_height.2 ?_)
  clear h
  induction t with
  | nil => rfl
  | node x l r ihl ihr =>
    have := pow_minHeight_le_numNodes_add_one (t := l)
    have := pow_minHeight_le_numNodes_add_one (t := r)
    simp only [minHeight_node, numNodes, two_pow_min_succ] at he
    have hh : minHeight l = minHeight r := Nat.pow_right_injective le_rfl (by simp only; omega)
    simp only [minHeight_node, height, ← ihl (by omega), ← ihr (by omega), hh, min_self, max_self]

/-- **Corollary 4.5** (Chapter 4): complete trees are precisely those with
`|t| + 1 = 2 ^ h t`. -/
theorem complete_iff_size {t : BinaryTree α} : complete t ↔ numNodes t + 1 = 2 ^ height t :=
  ⟨complete_size, fun h => by_contra fun hc => (not_complete_size_lt hc).ne h⟩

/-- **Exercise 4.8.** `acomplete ⟨l; x; r⟩` is the formula `B` built from
`acomplete`, `complete`, `h`, arithmetic and Boolean operations only:
Both children are almost complete, and either their heights are equal,
or one child is exactly one level taller and the shorter child is
complete. -/
theorem acomplete_node_iff {l r : BinaryTree α} {x : α} :
    acomplete (Node l x r) ↔
      acomplete l ∧ acomplete r ∧
        ((height l = height r) ∨
         (height l = height r + 1 ∧ complete r) ∨
         (height r = height l + 1 ∧ complete l)) := by
  simp only [acomplete_node, complete_iff_minHeight_eq_height]

end BraunTree
end Cslib.Algorithms.Lean
