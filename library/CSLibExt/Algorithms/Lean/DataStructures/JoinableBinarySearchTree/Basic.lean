/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`src/HOL/Data_Structures/Set2_Join.thy` (Isabelle/HOL, `HOL-Data_Structures`):
Copyright (c) 1986-2026, University of Cambridge, Technische Universitaet Muenchen,
and contributors. All rights reserved.
Licensed under the 3-clause BSD license in Isabelle's `COPYRIGHT` file
(https://github.com/isabelle-prover/mirror-isabelle/blob/master/COPYRIGHT).
Authors: Tobias Nipkow
-/

module

public import Mathlib.Tactic
public import Mathlib.Data.Set.Basic

/-!
# Joinable binary search trees: the generic join framework

The `Set2` interface of Chapter 10 of *Functional Data Structures and
Algorithms* (Nipkow, ed., book pp. 117–125, §10.1–§10.2): a binary tree
type `Tree α β` carrying a key and balancing information `β` in each node
(the search-tree order is the separate predicate `bst`), the
Figure 10.2 `JoinData` specification of `join` and its invariant `inv`,
and the derived operations `split_min`, `join2`, `split`, `insert`,
`delete`, `union`, `inter`, `diff`, `diff1` (Exercise 10.2), `insert'` /
`delete'` (Exercise 10.1), each with `set` / `bst` / `inv` correctness.
`tsize` counts nodes. Exercise 10.3 (2–3-tree join), the red–black join,
the AVL join, and the strongly joinable instances live in separate
modules of this family.

## Provenance

Adapted from the Isabelle formalization of Chapter 10: `Set2_Join` in
Isabelle/HOL's bundled `HOL-Data_Structures` library (the `Set2_Join`
locale: the book's specification, proved for red–black trees in
`Set2_Join_RBT.thy`), as re-exported through the AFP entry
`Joinable_BST_Work_Bounds` (`StronglyJoinable.thy`, which extends the
`Set2_Join` locale with `BalancedTree`; the interpretations for the
stored-height red–black and AVL trees are in `StronglyJoinableRBT.thy`
and `StronglyJoinableAVL.thy`). The book's
Chapter 10 statements are the ground truth for *what* is proved; the
Isabelle sources are the formal reference for the definitions.
-/

@[expose] public section

set_option autoImplicit false

universe u v

namespace Cslib.Algorithms.Lean
namespace JoinableBinarySearchTree

variable {α : Type u} {β : Type v} [LinearOrder α] [Inhabited β]

/-- Binary trees with a key and balancing information `β` in each node;
the search-tree order is the separate predicate `bst`.
`Tree α β` is the book's `(α × β) tree`. -/
public inductive Tree (α : Type u) (β : Type v) where
  | Leaf : Tree α β
  | Node : Tree α β → α × β → Tree α β → Tree α β
deriving DecidableEq


/-- `set_tree t`: the set of keys stored in `t` (book `set_tree`). -/
public def set_tree : Tree α β → Set α
  | .Leaf => ∅
  | .Node l (a, _) r => set_tree l ∪ {a} ∪ set_tree r

/-- `bst t`: `t` is a binary search tree. -/
public def bst : Tree α β → Prop
  | .Leaf => True
  | .Node l (a, _) r =>
      bst l ∧ bst r ∧ (∀ x ∈ set_tree l, x < a) ∧ (∀ y ∈ set_tree r, a < y)

omit [LinearOrder α] [Inhabited β] in
@[simp] public theorem set_tree_leaf : set_tree (Tree.Leaf : Tree α β) = ∅ := rfl
omit [LinearOrder α] [Inhabited β] in
@[simp] public theorem set_tree_node (l : Tree α β) (kv : α × β) (r : Tree α β) :
    set_tree (Tree.Node l kv r) = set_tree l ∪ {kv.1} ∪ set_tree r := rfl

omit [Inhabited β] in
public theorem bst_leaf : bst (Tree.Leaf : Tree α β) := trivial

omit [Inhabited β] in
public theorem bst_node {l r : Tree α β} {kv : α × β} :
    bst (Tree.Node l kv r) ↔
      bst l ∧ bst r ∧ (∀ x ∈ set_tree l, x < kv.1) ∧ (∀ y ∈ set_tree r, kv.1 < y) :=
  Iff.rfl

/-- The book's Figure 10.2 specification of `join` and `inv`, packaged as a
structure. The fields are *hypotheses* of the structure, not axioms:
instantiating `JoinData` requires proving them (see the red–black
instance `rbtJoinData` in `RedBlackJoin`). -/
public structure JoinData (α : Type u) (β : Type v) [LinearOrder α] [Inhabited β] where
  join : Tree α β → α → Tree α β → Tree α β
  inv : Tree α β → Prop
  /-- (Fig. 10.2) `inv ⟨⟩` -/
  inv_leaf : inv Tree.Leaf
  /-- (10.1) `set_tree (join l a r) = set_tree l ∪ {a} ∪ set_tree r` -/
  set_join : ∀ (l : Tree α β) (a : α) (r : Tree α β),
    set_tree (join l a r) = set_tree l ∪ {a} ∪ set_tree r
  /-- (10.2) `bst ⟨l; (a; _) ; r⟩ → bst (join l a r)` -/
  bst_join : ∀ (l : Tree α β) (a : α) (b : β) (r : Tree α β),
    bst (Tree.Node l (a, b) r) → bst (join l a r)
  /-- (10.3) `inv l ∧ inv r → inv (join l a r)` -/
  inv_join : ∀ (l : Tree α β) (a : α) (r : Tree α β),
    inv l → inv r → inv (join l a r)
  /-- (10.4) `inv ⟨l; (_; _) ; r⟩ → inv l ∧ inv r` -/
  inv_node : ∀ (l : Tree α β) (kv : α × β) (r : Tree α β),
    inv (Tree.Node l kv r) → inv l ∧ inv r

variable (J : JoinData α β)

/-- `split_min`: split off the leftmost (minimal) element, reassembling the
rest with `join` (book §10.2). `none` on the empty tree. -/
public def split_min : Tree α β → Option (α × Tree α β)
  | .Leaf => none
  | .Node .Leaf (a, _) r => some (a, r)
  | .Node (.Node ll kv' rl) (a, _) r =>
    match split_min (.Node ll kv' rl) with
    | none => none
    | some (m, l') => some (m, J.join l' a r)

/-- `join2 l r`: join two trees with no element in between, via `split_min`
(book §10.2). -/
public def join2 (l r : Tree α β) : Tree α β :=
  match split_min J r with
  | none => l
  | some (m, r') => J.join l m r'

/-- `split x t = (l, b, r)`: for a search tree `t` (the `bst t` premise of
`split_set`), `l` holds the elements `< x`, `r` the elements `> x`, and `b`
says whether `x` was present (book §10.2). The recursive result is bound
once with `let`, so each visited level makes at most one recursive call and
at most one `join` (calling it separately for each projection would be
exponential). `JoinData` bounds no cost of `join`, so this counts calls; it
is not a bound on the total work. -/
public def split (x : α) : Tree α β → Tree α β × Bool × Tree α β
  | .Leaf => (Tree.Leaf, false, Tree.Leaf)
  | .Node l (a, _) r =>
    if x < a then
      let s := split x l
      (s.1, s.2.1, J.join s.2.2 a r)
    else if x = a then (l, true, r)
    else
      let s := split x r
      (J.join l a s.1, s.2.1, s.2.2)

/-- `insert x t = join (split x t).1 x (split x t).2.2` (book §10.2).
The `split` result is shared with `let`. -/
public def insert (x : α) (t : Tree α β) : Tree α β :=
  let s := split J x t
  J.join s.1 x s.2.2

/-- `delete x t = join2 (split x t).1 (split x t).2.2` (book §10.2).
The `split` result is shared with `let`. -/
public def delete (x : α) (t : Tree α β) : Tree α β :=
  let s := split J x t
  join2 J s.1 s.2.2

/-- `union` (book Fig. 10.3): divide and conquer on the first tree,
splitting the second at each pivot. Both base cases of Fig. 10.3 are
equations: `union Leaf t₂ = t₂` *and* `union t₁ Leaf = t₁` (the second
one matters: without it `union t Leaf` would be rebuilt via `join`,
which need not return `t` — e.g. red–black `join` repaints the root). -/
public def union : Tree α β → Tree α β → Tree α β
  | .Leaf, t₂ => t₂
  | t₁, .Leaf => t₁
  | .Node l₁ (a, _) r₁, t₂ =>
    let s := split J a t₂
    J.join (union l₁ s.1) a (union r₁ s.2.2)

/-- `inter` (book Fig. 10.3). The `split` result is shared with `let`. -/
public def inter : Tree α β → Tree α β → Tree α β
  | .Leaf, _ => Tree.Leaf
  | _, .Leaf => Tree.Leaf
  | .Node l₁ (a, _) r₁, t₂ =>
    let s := split J a t₂
    if s.2.1 then
      J.join (inter l₁ s.1) a (inter r₁ s.2.2)
    else
      join2 J (inter l₁ s.1) (inter r₁ s.2.2)

/-- `diff` (book Fig. 10.3): divide and conquer on the *second* tree,
splitting the first at each pivot. Both base cases of Fig. 10.3 are
equations, in the book's order: `diff Leaf t₂ = Leaf` comes first, so the
recursion stops as soon as a split leaves the first tree empty, and then
`diff t₁ Leaf = t₁`. Structural recursion on the second argument; the
`split` result is shared with `let`. -/
public def diff : Tree α β → Tree α β → Tree α β
  | .Leaf, _ => Tree.Leaf
  | t₁, .Leaf => t₁
  | t₁, .Node l₂ (a, _) r₂ =>
    let s := split J a t₁
    join2 J (diff s.1 l₂) (diff s.2.2 r₂)

/-! ### Auxiliary lemmas about `set_tree` and `bst` -/

omit [LinearOrder α] [Inhabited β] in
public theorem mem_set_tree_node {l r : Tree α β} {kv : α × β} {x : α} :
    x ∈ set_tree (Tree.Node l kv r) ↔ x ∈ set_tree l ∨ x = kv.1 ∨ x ∈ set_tree r := by
  simp only [set_tree_node, Set.mem_union, Set.mem_singleton_iff]
  tauto

/-- Membership in a `join`: for arbitrary trees `l` and `r` (neither `bst` nor
`inv` is assumed), `x` is a key of `join l a r` if and only if it is a key of
`l`, equals `a`, or is a key of `r`. -/
private theorem mem_join {l r : Tree α β} {a x : α} :
    x ∈ set_tree (J.join l a r) ↔ x ∈ set_tree l ∨ x = a ∨ x ∈ set_tree r := by
  rw [J.set_join, ← mem_set_tree_node (kv := (a, default))]
  rfl

/-- `split_min` on an arbitrary tree `t`: either `t` is empty and the result is
`none`, or the result is `some (m, t')` for some `m` and `t'`, where the keys of
`t` are exactly `m` and the keys of `t'`; if `bst t`, then `bst t'` and `m` is
less than every key of `t'`; and if `inv t`, then `inv t'`. -/
private theorem split_min_spec (t : Tree α β) : (t = .Leaf ∧ split_min J t = none) ∨
    ∃ m t', split_min J t = some (m, t') ∧ (∀ x, x ∈ set_tree t ↔ x = m ∨ x ∈ set_tree t') ∧
      (bst t → bst t' ∧ ∀ x ∈ set_tree t', m < x) ∧ (J.inv t → J.inv t') := by
  fun_induction split_min J t with
  | case1 => exact Or.inl ⟨rfl, rfl⟩
  | case2 a b r =>
    refine Or.inr ⟨a, r, rfl, fun x => ?_, fun h => ⟨h.2.1, h.2.2.2⟩,
      fun h => (J.inv_node _ _ _ h).2⟩
    rw [mem_set_tree_node]
    simp
  | case3 ll kv' rl a b r h ih => simp [h] at ih
  | case4 ll kv' rl a b r m l' h ih =>
    obtain ⟨m', t', h', hmem, hb, hi⟩ := ih.resolve_left (by simp)
    obtain ⟨rfl, rfl⟩ : m = m' ∧ l' = t' := by simpa [h] using h'
    refine Or.inr ⟨m, _, rfl, fun x => ?_, fun ht => ?_, fun ht => ?_⟩
    · rw [mem_set_tree_node, hmem, mem_join]
      tauto
    · obtain ⟨hl, hr, hlt, hgt⟩ := bst_node.1 ht
      refine ⟨J.bst_join _ a b _ ⟨(hb hl).1, hr, fun x hx => hlt x ((hmem x).2 (Or.inr hx)), hgt⟩,
        fun x hx => ?_⟩
      have hm := hlt m ((hmem m).2 (Or.inl rfl))
      rcases (mem_join J).1 hx with hx | rfl | hx
      · exact (hb hl).2 x hx
      · exact hm
      · exact hm.trans (hgt x hx)
    · exact J.inv_join _ _ _ (hi (J.inv_node _ _ _ ht).1) (J.inv_node _ _ _ ht).2

-- split_min correctness (book §10.2.1, three statements)
public theorem split_min_set {t : Tree α β} {m : α} {t' : Tree α β}
    (h : split_min J t = some (m, t')) (hne : t ≠ Tree.Leaf) :
    m ∈ set_tree t ∧ set_tree t = {m} ∪ set_tree t' := by
  obtain ⟨rfl, -⟩ | ⟨m', r, h', hmem, -⟩ := split_min_spec J t
  · exact absurd rfl hne
  · obtain ⟨rfl, rfl⟩ : m' = m ∧ r = t' := by simpa [h'] using h
    exact ⟨(hmem m').2 (Or.inl rfl), Set.ext hmem⟩

public theorem split_min_bst {t : Tree α β} {m : α} {t' : Tree α β}
    (h : split_min J t = some (m, t')) (hbst : bst t) (hne : t ≠ Tree.Leaf) :
    bst t' ∧ ∀ x ∈ set_tree t', m < x := by
  obtain ⟨rfl, -⟩ | ⟨m', r, h', -, hb, -⟩ := split_min_spec J t
  · exact absurd rfl hne
  · obtain ⟨rfl, rfl⟩ : m' = m ∧ r = t' := by simpa [h'] using h
    exact hb hbst

public theorem split_min_inv {t : Tree α β} {m : α} {t' : Tree α β}
    (h : split_min J t = some (m, t')) (hinv : J.inv t) (hne : t ≠ Tree.Leaf) :
    J.inv t' := by
  obtain ⟨rfl, -⟩ | ⟨m', r, h', -, -, hi⟩ := split_min_spec J t
  · exact absurd rfl hne
  · obtain ⟨rfl, rfl⟩ : m' = m ∧ r = t' := by simpa [h'] using h
    exact hi hinv

/-- `split_min` is defined (is `some`) on every non-empty tree. -/
public theorem split_min_some {t : Tree α β} (hne : t ≠ Tree.Leaf) :
    ∃ m t', split_min J t = some (m, t') := by
  obtain ⟨rfl, -⟩ | ⟨m, t', h, -⟩ := split_min_spec J t
  · exact absurd rfl hne
  · exact ⟨m, t', h⟩

/-- `join2` correctness (book §10.2.1, (10.5) and the two preservation
properties). -/
public theorem join2_set (l r : Tree α β) :
    set_tree (join2 J l r) = set_tree l ∪ set_tree r := by
  obtain ⟨rfl, h⟩ | ⟨m, r', h, hmem, -⟩ := split_min_spec J r <;> simp only [join2, h]
  · simp
  · ext y
    simp only [mem_join, Set.mem_union, hmem]

public theorem join2_bst {l r : Tree α β} (hbst_l : bst l) (hbst_r : bst r)
    (hsep : ∀ x ∈ set_tree l, ∀ y ∈ set_tree r, x < y) :
    bst (join2 J l r) := by
  obtain ⟨rfl, h⟩ | ⟨m, r', h, hmem, hb, -⟩ := split_min_spec J r <;> simp only [join2, h]
  · exact hbst_l
  · exact J.bst_join l m default r' ⟨hbst_l, (hb hbst_r).1,
      fun x hx => hsep x hx m ((hmem m).2 (Or.inl rfl)), (hb hbst_r).2⟩

public theorem join2_inv {l r : Tree α β} (hinv_l : J.inv l) (hinv_r : J.inv r) :
    J.inv (join2 J l r) := by
  obtain ⟨rfl, h⟩ | ⟨m, r', h, -, -, hi⟩ := split_min_spec J r <;> simp only [join2, h]
  · exact hinv_l
  · exact J.inv_join l m r' hinv_l (hi hinv_r)

/-- `split` set/boolean properties (book §10.2.1, (10.6)); needs `bst` only. -/
public theorem split_set (t : Tree α β) (x : α) (hbst : bst t) :
    set_tree (split J x t).1 = {y ∈ set_tree t | y < x} ∧
    set_tree (split J x t).2.2 = {y ∈ set_tree t | x < y} ∧
    ((split J x t).2.1 = true ↔ x ∈ set_tree t) := by
  simp only [Set.ext_iff, Set.mem_sep_iff]
  induction t with
  | Leaf => simp [split]
  | Node l kv r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := bst_node.1 hbst
    simp only [split]
    split_ifs <;> simp only [mem_join, mem_set_tree_node] <;> grind

/-- Membership in the two parts of `split x t` for a search tree `t` (`bst t`):
`y` is a key of `(split x t).1` if and only if it is a key of `t` and `y < x`,
and a key of `(split x t).2.2` if and only if it is a key of `t` and `x < y`. -/
private theorem mem_split {t : Tree α β} {x y : α} (hbst : bst t) :
    (y ∈ set_tree (split J x t).1 ↔ y ∈ set_tree t ∧ y < x) ∧
    (y ∈ set_tree (split J x t).2.2 ↔ y ∈ set_tree t ∧ x < y) :=
  have hsp := split_set J t x hbst
  ⟨Set.ext_iff.1 hsp.1 y, Set.ext_iff.1 hsp.2.1 y⟩

/-- `split` preserves `bst` (book §10.2.1, (10.6)); needs `bst` only. -/
public theorem split_bst (t : Tree α β) (x : α) (hbst : bst t) :
    bst (split J x t).1 ∧ bst (split J x t).2.2 := by
  induction t with
  | Leaf => exact ⟨trivial, trivial⟩
  | Node l kv r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := bst_node.1 hbst
    simp only [split]
    split_ifs
    · exact ⟨(ihl hl).1, J.bst_join _ _ kv.2 _
        ⟨(ihl hl).2, hr, fun y hy => hlt y ((mem_split J hl).2.1 hy).1, hgt⟩⟩
    · exact ⟨hl, hr⟩
    · exact ⟨J.bst_join _ _ kv.2 _
        ⟨hl, (ihr hr).1, hlt, fun y hy => hgt y ((mem_split J hr).1.1 hy).1⟩, (ihr hr).2⟩

/-- `split` preserves `inv` (book §10.2.1); needs `inv` only. -/
public theorem split_inv (t : Tree α β) (x : α) (hinv : J.inv t) :
    J.inv (split J x t).1 ∧ J.inv (split J x t).2.2 := by
  induction t with
  | Leaf => exact ⟨J.inv_leaf, J.inv_leaf⟩
  | Node l kv r ihl ihr =>
    obtain ⟨hl, hr⟩ := J.inv_node l kv r hinv
    simp only [split]
    split_ifs
    · exact ⟨(ihl hl).1, J.inv_join _ _ _ (ihl hl).2 hr⟩
    · exact ⟨hl, hr⟩
    · exact ⟨J.inv_join _ _ _ hl (ihr hr).1, (ihr hr).2⟩

/-- `split` correctness, all together (book §10.2.1, (10.6) and preservation). -/
public theorem split_spec (t : Tree α β) (x : α) (hbst : bst t) (hinv : J.inv t) :
    set_tree (split J x t).1 = {y ∈ set_tree t | y < x} ∧
    set_tree (split J x t).2.2 = {y ∈ set_tree t | x < y} ∧
    ((split J x t).2.1 = true ↔ x ∈ set_tree t) ∧
    bst (split J x t).1 ∧ bst (split J x t).2.2 ∧
    J.inv (split J x t).1 ∧ J.inv (split J x t).2.2 :=
  have ⟨h1, h2, h3⟩ := split_set J t x hbst
  have ⟨h4, h5⟩ := split_bst J t x hbst
  ⟨h1, h2, h3, h4, h5, split_inv J t x hinv⟩

/-- `union` set property (book §10.2.1). Only `bst t₂` is needed. -/
public theorem union_set (t₁ t₂ : Tree α β) (hbst₂ : bst t₂) :
    set_tree (union J t₁ t₂) = set_tree t₁ ∪ set_tree t₂ := by
  fun_induction union J t₁ t₂ with
  | case1 | case2 => simp
  | case3 l a b r t₂ _ s ihl ihr =>
    ext y
    have := mem_split (x := a) (y := y) J hbst₂
    have hsp := split_bst J t₂ a hbst₂
    rw [mem_join, ihl hsp.1, ihr hsp.2]
    grind [mem_set_tree_node]

/-- `union` preserves `bst` (book §10.2.1). -/
public theorem union_bst (t₁ t₂ : Tree α β) (hbst₁ : bst t₁) (hbst₂ : bst t₂) :
    bst (union J t₁ t₂) := by
  fun_induction union J t₁ t₂ with
  | case1 | case2 => assumption
  | case3 l a b r t₂ _ s ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := bst_node.1 hbst₁
    have hsp := split_bst J t₂ a hbst₂
    refine J.bst_join _ a b _ ⟨ihl hl hsp.1, ihr hr hsp.2, fun y hy => ?_, fun y hy => ?_⟩
    · rw [union_set J _ _ hsp.1] at hy
      exact hy.elim (hlt y) fun hy => ((mem_split J hbst₂).1.1 hy).2
    · rw [union_set J _ _ hsp.2] at hy
      exact hy.elim (hgt y) fun hy => ((mem_split J hbst₂).2.1 hy).2

/-- `union` preserves `inv` (book §10.2.1). -/
public theorem union_inv (t₁ t₂ : Tree α β) (hinv₁ : J.inv t₁) (hinv₂ : J.inv t₂) :
    J.inv (union J t₁ t₂) := by
  fun_induction union J t₁ t₂ with
  | case1 | case2 => assumption
  | case3 l a b r t₂ _ s ihl ihr =>
    have h := J.inv_node _ _ _ hinv₁
    have hs := split_inv J t₂ a hinv₂
    exact J.inv_join _ _ _ (ihl h.1 hs.1) (ihr h.2 hs.2)

/-- Book Fig. 10.3, first base case for `union`. -/
public theorem union_left_leaf (t : Tree α β) : union J Tree.Leaf t = t := rfl

/-- Book Fig. 10.3, second base case for `union`. -/
public theorem union_right_leaf (t : Tree α β) : union J t Tree.Leaf = t := by
  cases t <;> rfl

/-- Book Fig. 10.3, first base case for `diff` (the first equation of its
definition). -/
public theorem diff_leaf (t₂ : Tree α β) : diff J Tree.Leaf t₂ = Tree.Leaf := by
  cases t₂ <;> rfl

/-- `inter` set property (book §10.2.1). -/
public theorem inter_set (t₁ t₂ : Tree α β) (hbst₁ : bst t₁) (hbst₂ : bst t₂) :
    set_tree (inter J t₁ t₂) = set_tree t₁ ∩ set_tree t₂ := by
  fun_induction inter J t₁ t₂ with
  | case1 | case2 => simp
  | case3 l a b r t₂ _ s hs ihl ihr | case4 l a b r t₂ _ s hs ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := bst_node.1 hbst₁
    ext y
    have := mem_split (x := a) (y := y) J hbst₂
    have ha := (split_set J t₂ a hbst₂).2.2
    have hsp := split_bst J t₂ a hbst₂
    simp only [mem_join, join2_set, ihl hl hsp.1, ihr hr hsp.2, mem_set_tree_node, Set.mem_union,
      Set.mem_inter_iff]
    grind

/-- `inter` preserves `bst` (book §10.2.1). -/
public theorem inter_bst (t₁ t₂ : Tree α β) (hbst₁ : bst t₁) (hbst₂ : bst t₂) :
    bst (inter J t₁ t₂) := by
  fun_induction inter J t₁ t₂ with
  | case1 | case2 => exact trivial
  | case3 l a b r t₂ _ s hs ihl ihr | case4 l a b r t₂ _ s hs ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := bst_node.1 hbst₁
    have hsp := split_bst J t₂ a hbst₂
    have h₁ : ∀ y ∈ set_tree (inter J l s.1), y < a := fun y hy =>
      hlt y (inter_set J _ _ hl hsp.1 ▸ hy).1
    have h₂ : ∀ y ∈ set_tree (inter J r s.2.2), a < y := fun y hy =>
      hgt y (inter_set J _ _ hr hsp.2 ▸ hy).1
    first
    | exact J.bst_join _ a b _ ⟨ihl hl hsp.1, ihr hr hsp.2, h₁, h₂⟩
    | exact join2_bst J (ihl hl hsp.1) (ihr hr hsp.2) fun x hx y hy => (h₁ x hx).trans (h₂ y hy)

/-- `inter` preserves `inv` (book §10.2.1). -/
public theorem inter_inv (t₁ t₂ : Tree α β) (hinv₁ : J.inv t₁) (hinv₂ : J.inv t₂) :
    J.inv (inter J t₁ t₂) := by
  fun_induction inter J t₁ t₂ with
  | case1 | case2 => exact J.inv_leaf
  | case3 l a b r t₂ _ s hs ihl ihr | case4 l a b r t₂ _ s hs ihl ihr =>
    have h := J.inv_node _ _ _ hinv₁
    have hs := split_inv J t₂ a hinv₂
    first
    | exact J.inv_join _ _ _ (ihl h.1 hs.1) (ihr h.2 hs.2)
    | exact join2_inv J (ihl h.1 hs.1) (ihr h.2 hs.2)

/-- `diff` set property (book §10.2.1). -/
public theorem diff_set (t₁ t₂ : Tree α β) (hbst₁ : bst t₁) (hbst₂ : bst t₂) :
    set_tree (diff J t₁ t₂) = set_tree t₁ \ set_tree t₂ := by
  fun_induction diff J t₁ t₂ with
  | case1 | case2 => simp
  | case3 t₁ l a b r _ s ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := bst_node.1 hbst₂
    ext y
    have := mem_split (x := a) (y := y) J hbst₁
    have hsp := split_bst J t₁ a hbst₁
    simp only [join2_set, ihl hsp.1 hl, ihr hsp.2 hr, mem_set_tree_node, Set.mem_union,
      Set.mem_sdiff]
    grind

/-- `diff` preserves `bst` (book §10.2.1). -/
public theorem diff_bst (t₁ t₂ : Tree α β) (hbst₁ : bst t₁) (hbst₂ : bst t₂) :
    bst (diff J t₁ t₂) := by
  fun_induction diff J t₁ t₂ with
  | case1 | case2 => assumption
  | case3 t₁ l a b r _ s ihl ihr =>
    obtain ⟨hl, hr, -⟩ := bst_node.1 hbst₂
    have hsp := split_bst J t₁ a hbst₁
    refine join2_bst J (ihl hsp.1 hl) (ihr hsp.2 hr) fun x hx y hy => ?_
    rw [diff_set J _ _ hsp.1 hl] at hx
    rw [diff_set J _ _ hsp.2 hr] at hy
    exact ((mem_split J hbst₁).1.1 hx.1).2.trans ((mem_split J hbst₁).2.1 hy.1).2

/-- `diff` preserves `inv` (book §10.2.1). -/
public theorem diff_inv (t₁ t₂ : Tree α β) (hinv₁ : J.inv t₁) (hinv₂ : J.inv t₂) :
    J.inv (diff J t₁ t₂) := by
  fun_induction diff J t₁ t₂ with
  | case1 | case2 => assumption
  | case3 t₁ l a b r _ s ihl ihr =>
    have h := J.inv_node _ _ _ hinv₂
    have hs := split_inv J t₁ a hinv₁
    exact join2_inv J (ihl hs.1 h.1) (ihr hs.2 h.2)

/-- `insert` via `split` + `join`: set property. -/
public theorem insert_set (x : α) (t : Tree α β) (hbst : bst t) :
    set_tree (insert J x t) = set_tree t ∪ {x} := by
  ext y
  have := mem_split (x := x) (y := y) J hbst
  simp only [insert, mem_join, Set.mem_union, Set.mem_singleton_iff]
  grind

/-- `insert` preserves `bst`. -/
public theorem insert_bst (x : α) (t : Tree α β) (hbst : bst t) :
    bst (insert J x t) :=
  have hsp := split_bst J t x hbst
  J.bst_join _ x default _ ⟨hsp.1, hsp.2, fun _ hy => ((mem_split J hbst).1.1 hy).2,
    fun _ hy => ((mem_split J hbst).2.1 hy).2⟩

/-- `insert` preserves `inv`. -/
public theorem insert_inv (x : α) (t : Tree α β) (hinv : J.inv t) :
    J.inv (insert J x t) :=
  J.inv_join _ _ _ (split_inv J t x hinv).1 (split_inv J t x hinv).2

/-- `delete` via `split` + `join2`: set property. -/
public theorem delete_set (x : α) (t : Tree α β) (hbst : bst t) :
    set_tree (delete J x t) = set_tree t \ {x} := by
  ext y
  have := mem_split (x := x) (y := y) J hbst
  simp only [delete, join2_set, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  grind

/-- `delete` preserves `bst`. -/
public theorem delete_bst (x : α) (t : Tree α β) (hbst : bst t) :
    bst (delete J x t) :=
  have hsp := split_bst J t x hbst
  join2_bst J hsp.1 hsp.2 fun _ hy _ hz =>
    ((mem_split J hbst).1.1 hy).2.trans ((mem_split J hbst).2.1 hz).2

/-- `delete` preserves `inv`. -/
public theorem delete_inv (x : α) (t : Tree α β) (hinv : J.inv t) :
    J.inv (delete J x t) :=
  join2_inv J (split_inv J t x hinv).1 (split_inv J t x hinv).2

/-- Singleton tree `join ⟨⟩ x ⟨⟩` (used in Exercise 10.1). -/
public def singleton (x : α) : Tree α β := J.join Tree.Leaf x Tree.Leaf

public theorem singleton_set (x : α) : set_tree (singleton J x) = {x} := by
  simp [singleton, J.set_join]

public theorem singleton_bst (x : α) : bst (singleton J x) := by
  exact J.bst_join _ _ default _
    ⟨trivial, trivial, by simp, by simp⟩

public theorem singleton_inv (x : α) : J.inv (singleton J x) :=
  J.inv_join _ _ _ J.inv_leaf J.inv_leaf

/-- Exercise 10.1: `insert'` via `union` and `join`. The singleton comes
first: `union` recurses on its first argument, so this walks only the
singleton (one `split` of `t`), instead of traversing all of `t`. -/
public def insert' (x : α) (t : Tree α β) : Tree α β := union J (singleton J x) t

public theorem insert'_set (x : α) (t : Tree α β) (hbst : bst t) :
    set_tree (insert' J x t) = set_tree t ∪ {x} := by
  simp only [insert', union_set J (singleton J x) t hbst, singleton_set]
  exact Set.union_comm _ _

public theorem insert'_bst (x : α) (t : Tree α β) (hbst : bst t) :
    bst (insert' J x t) :=
  union_bst J (singleton J x) t (singleton_bst J x) hbst

public theorem insert'_inv (x : α) (t : Tree α β) (hinv : J.inv t) :
    J.inv (insert' J x t) :=
  union_inv J (singleton J x) t (singleton_inv J x) hinv

/-- Exercise 10.1: `delete'` via `diff`. -/
public def delete' (x : α) (t : Tree α β) : Tree α β := diff J t (singleton J x)

public theorem delete'_set (x : α) (t : Tree α β) (hbst : bst t) :
    set_tree (delete' J x t) = set_tree t \ {x} := by
  simp [delete', diff_set J t (singleton J x) hbst (singleton_bst J x), singleton_set]

public theorem delete'_bst (x : α) (t : Tree α β) (hbst : bst t) :
    bst (delete' J x t) :=
  diff_bst J t (singleton J x) hbst (singleton_bst J x)

public theorem delete'_inv (x : α) (t : Tree α β) (hinv : J.inv t) :
    J.inv (delete' J x t) :=
  diff_inv J t (singleton J x) hinv (singleton_inv J x)

/-- Exercise 10.2: `diff1` — pattern-match on `t₁`, split `t₂`. Unlike
`diff` (whose pivot comes from `t₂`, so it is always present), the pivot
`a` here comes from `t₁` and may or may not be in `t₂`: include it via
`join` when it is absent (`b = false`), exclude it via `join2` when
present (`b = true`). The exercise changes only the recursive equation of
Fig. 10.3, so both base cases stay: `diff1 Leaf t₂ = Leaf` and
`diff1 t₁ Leaf = t₁` (without the second, `diff1 t Leaf` would rebuild `t`
with `join`, which need not return `t`: red–black `join` repaints a red
root). -/
public def diff1 : Tree α β → Tree α β → Tree α β
  | .Leaf, _ => Tree.Leaf
  | t₁, .Leaf => t₁
  | .Node l₁ (a, _) r₁, t₂ =>
    let s := split J a t₂
    if s.2.1 then
      join2 J (diff1 l₁ s.1) (diff1 r₁ s.2.2)
    else
      J.join (diff1 l₁ s.1) a (diff1 r₁ s.2.2)

public theorem diff1_set (t₁ t₂ : Tree α β) (hbst₁ : bst t₁) (hbst₂ : bst t₂) :
    set_tree (diff1 J t₁ t₂) = set_tree t₁ \ set_tree t₂ := by
  fun_induction diff1 J t₁ t₂ with
  | case1 | case2 => simp
  | case3 l a b r t₂ _ s hs ihl ihr | case4 l a b r t₂ _ s hs ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := bst_node.1 hbst₁
    ext y
    have := mem_split (x := a) (y := y) J hbst₂
    have ha := (split_set J t₂ a hbst₂).2.2
    have hsp := split_bst J t₂ a hbst₂
    simp only [mem_join, join2_set, ihl hl hsp.1, ihr hr hsp.2, mem_set_tree_node, Set.mem_union,
      Set.mem_sdiff]
    grind

public theorem diff1_bst (t₁ t₂ : Tree α β) (hbst₁ : bst t₁) (hbst₂ : bst t₂) :
    bst (diff1 J t₁ t₂) := by
  fun_induction diff1 J t₁ t₂ with
  | case1 | case2 => assumption
  | case3 l a b r t₂ _ s hs ihl ihr | case4 l a b r t₂ _ s hs ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := bst_node.1 hbst₁
    have hsp := split_bst J t₂ a hbst₂
    have h₁ : ∀ y ∈ set_tree (diff1 J l s.1), y < a := fun y hy =>
      hlt y (diff1_set J _ _ hl hsp.1 ▸ hy).1
    have h₂ : ∀ y ∈ set_tree (diff1 J r s.2.2), a < y := fun y hy =>
      hgt y (diff1_set J _ _ hr hsp.2 ▸ hy).1
    first
    | exact J.bst_join _ a b _ ⟨ihl hl hsp.1, ihr hr hsp.2, h₁, h₂⟩
    | exact join2_bst J (ihl hl hsp.1) (ihr hr hsp.2) fun x hx y hy => (h₁ x hx).trans (h₂ y hy)

/-- `diff1` preserves `inv` (Exercise 10.2). -/
public theorem diff1_inv (t₁ t₂ : Tree α β) (hinv₁ : J.inv t₁) (hinv₂ : J.inv t₂) :
    J.inv (diff1 J t₁ t₂) := by
  fun_induction diff1 J t₁ t₂ with
  | case1 | case2 => assumption
  | case3 l a b r t₂ _ s hs ihl ihr | case4 l a b r t₂ _ s hs ihl ihr =>
    have h := J.inv_node _ _ _ hinv₁
    have hs := split_inv J t₂ a hinv₂
    first
    | exact J.inv_join _ _ _ (ihl h.1 hs.1) (ihr h.2 hs.2)
    | exact join2_inv J (ihl h.1 hs.1) (ihr h.2 hs.2)

/-- Number of nodes (Isabelle `size`). Named `tsize` to avoid clashing with
generic `size` lemmas. -/
public def tsize : Tree α β → ℕ
  | .Leaf => 0
  | .Node l _ r => tsize l + tsize r + 1

end JoinableBinarySearchTree

end Cslib.Algorithms.Lean
