/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Joinable_BST_Work_Bounds/StronglyJoinableRBT.thy` (Archive of Formal Proofs, entry
`Joinable_BST_Work_Bounds`, https://www.isa-afp.org/entries/Joinable_BST_Work_Bounds.html):
Copyright (c) 2004, Gerwin Klein, Tobias Nipkow, Lawrence C. Paulson
Copyright (c) 2004, contributing authors (see author notice in individual files)
All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Marco Haucke
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.JoinableBinarySearchTree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.JoinableBinarySearchTree.StronglyJoinable
public import CSLibExt.Algorithms.Lean.DataStructures.JoinableBinarySearchTree.RedBlackJoin
public import Mathlib.Tactic

/-!
# Joinable binary search trees: stored-height red–black join

The stored-black-height red–black `join` of Blelloch et al.: every node
stores its color together with its black height, read in constant time
instead of recomputed. `scol` / `sbh` / `sR` / `sB` / `sinvc` /
`sinvc2` / `sinvh` / `srbt`, the rebalancing helpers `sbaliL` /
`sbaliR`, `sjoinL` / `sjoinR` / `sblacken` / `sjoin` with `set` /
`bst` / `inv` / `tsize` correctness and the `JoinData` instance
`sjoinData`, the rank `srk` with its `rule_mono` / `rule_sub` lemmas,
the timing functions `TsjoinL` / `TsjoinR` / `Tsjoin` with the cost
rule, and the `StronglyJoinableData` instance `sStronglyJoinable`.

Two deviations from the Figure 10.4 join are essential here: `sblacken`
paints the root black only when it is red with a red child, and `sjoin`
combines two black inputs of equal black height with a *red* node; both
are necessary for the rank of a join to exceed the larger input rank by
at most one. The timing functions charge one unit for every call of
`sjoinL` / `sjoinR`, the stopping call included (as AFP's `time_fun`
does), and zero for non-recursive helpers and for the equal-height case.

## Provenance

`StronglyJoinableRBT.thy` in the AFP entry `Joinable_BST_Work_Bounds`.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace JoinableBinarySearchTree

variable {α : Type u}

-- ## Red–black trees with stored black height (`StronglyJoinableRBT.thy`)
-- The `join` of Blelloch et al. stores the black height in every node and
-- reads it in constant time, so the metadata field holds the color
-- together with the black height. The library `Set2_Join_RBT` join
-- recomputes the black height on every step instead. Two further
-- deviations concern the root color: this `join` paints the root black
-- only when it is red with a red child, and combines two black inputs of
-- equal black height with a *red* node. Both are necessary for the rank
-- of a join to exceed the larger input rank by at most one.

/-- Color of a stored-height tree (`StronglyJoinableRBT.col`). -/
public def scol : Tree α (Color × ℕ) → Color
  | .Leaf => .Black
  | .Node _ kv _ => kv.2.1

/-- Stored black height (`StronglyJoinableRBT.bh`), read, not recomputed. -/
public def sbh : Tree α (Color × ℕ) → ℕ
  | .Leaf => 0
  | .Node _ kv _ => kv.2.2

/-- Red node constructor with stored height (`StronglyJoinableRBT.R`). -/
public def sR (l : Tree α (Color × ℕ)) (a : α) (r : Tree α (Color × ℕ)) :
    Tree α (Color × ℕ) :=
  .Node l (a, (.Red, sbh l)) r

/-- Black node constructor with stored height (`StronglyJoinableRBT.B`). -/
public def sB (l : Tree α (Color × ℕ)) (a : α) (r : Tree α (Color × ℕ)) :
    Tree α (Color × ℕ) :=
  .Node l (a, (.Black, sbh l + 1)) r

/-- Color invariant for stored-height trees (`invc`). -/
public def sinvc : Tree α (Color × ℕ) → Prop
  | .Leaf => True
  | .Node l kv r =>
    (kv.2.1 = .Red → scol l = .Black ∧ scol r = .Black) ∧ sinvc l ∧ sinvc r

/-- Weaker color invariant (`invc2`): a red root may have a red child. -/
public def sinvc2 : Tree α (Color × ℕ) → Prop
  | .Leaf => True
  | .Node l _ r => sinvc l ∧ sinvc r

/-- Black-height invariant (`invh`): sibling black heights agree and the
stored height is `sbh` of the left child, plus one if the node is black. -/
public def sinvh : Tree α (Color × ℕ) → Prop
  | .Leaf => True
  | .Node l kv r =>
    sbh l = sbh r ∧ kv.2.2 = (if kv.2.1 = .Black then sbh l + 1 else sbh l) ∧ sinvh l ∧ sinvh r

/-- Stored-height red–black invariant (`rbt`): `invc ∧ invh`. -/
public def srbt (t : Tree α (Color × ℕ)) : Prop := sinvc t ∧ sinvh t

/-- `baliL` for stored black heights (same two red patterns, `sR`/`sB`
constructors). -/
public def sbaliL : Tree α (Color × ℕ) → α → Tree α (Color × ℕ) → Tree α (Color × ℕ)
  | .Node (.Node t1 (a, (.Red, _)) t2) (b, (.Red, _)) t3, c, t4 =>
    sR (sB t1 a t2) b (sB t3 c t4)
  | .Node t1 (a, (.Red, _)) (.Node t2 (b, (.Red, _)) t3), c, t4 =>
    sR (sB t1 a t2) b (sB t3 c t4)
  | t1, a, t2 => sB t1 a t2

/-- `baliR` for stored black heights. -/
public def sbaliR : Tree α (Color × ℕ) → α → Tree α (Color × ℕ) → Tree α (Color × ℕ)
  | t1, a, .Node t2 (b, (.Red, _)) (.Node t3 (c, (.Red, _)) t4) =>
    sR (sB t1 a t2) b (sB t3 c t4)
  | t1, a, .Node (.Node t2 (b, (.Red, _)) t3) (c, (.Red, _)) t4 =>
    sR (sB t1 a t2) b (sB t3 c t4)
  | t1, a, t2 => sB t1 a t2

/-- `set` for `sbaliL` (Isabelle `set_baliL`). -/
public theorem set_sbaliL (l : Tree α (Color × ℕ)) (a : α) (r : Tree α (Color × ℕ)) :
    set_tree (sbaliL l a r) = set_tree l ∪ {a} ∪ set_tree r := by
  fun_cases sbaliL l a r <;> ext y <;> simp only [sR, sB, set_tree, Set.mem_union] <;> tauto

/-- `set` for `sbaliR` (Isabelle `set_baliR`). -/
public theorem set_sbaliR (l : Tree α (Color × ℕ)) (a : α) (r : Tree α (Color × ℕ)) :
    set_tree (sbaliR l a r) = set_tree l ∪ {a} ∪ set_tree r := by
  fun_cases sbaliR l a r <;> ext y <;> simp only [sR, sB, set_tree, Set.mem_union] <;> tauto

/-- `bst` for `sbaliL` (Isabelle `bst_baliL`). -/
public theorem bst_sbaliL [LinearOrder α] (l : Tree α (Color × ℕ)) (a : α) (r : Tree α (Color × ℕ))
    (hbl : bst l) (hbr : bst r) (hl : ∀ x ∈ set_tree l, x < a)
    (hr : ∀ y ∈ set_tree r, a < y) : bst (sbaliL l a r) := by
  fun_cases sbaliL l a r <;> simp_all [bst, sR, sB, set_tree] <;> aesop (add unsafe lt_trans)

/-- `bst` for `sbaliR` (Isabelle `bst_baliR`). -/
public theorem bst_sbaliR [LinearOrder α] (l : Tree α (Color × ℕ)) (a : α) (r : Tree α (Color × ℕ))
    (hbl : bst l) (hbr : bst r) (hl : ∀ x ∈ set_tree l, x < a)
    (hr : ∀ y ∈ set_tree r, a < y) : bst (sbaliR l a r) := by
  fun_cases sbaliR l a r <;> simp_all [bst, sR, sB, set_tree] <;> aesop (add unsafe lt_trans)

/-- `tsize` for `sbaliL` (Isabelle `size_baliL`). -/
public theorem tsize_sbaliL (l : Tree α (Color × ℕ)) (a : α) (r : Tree α (Color × ℕ)) :
    tsize (sbaliL l a r) = tsize l + tsize r + 1 := by
  fun_cases sbaliL l a r <;> simp [tsize, sR, sB] <;> omega

/-- `tsize` for `sbaliR` (Isabelle `size_baliR`). -/
public theorem tsize_sbaliR (l : Tree α (Color × ℕ)) (a : α) (r : Tree α (Color × ℕ)) :
    tsize (sbaliR l a r) = tsize l + tsize r + 1 := by
  fun_cases sbaliR l a r <;> simp [tsize, sR, sB] <;> omega

/-- Invariants for `sbaliL` (Isabelle `inv_baliL`). -/
public theorem sbaliL_inv (l : Tree α (Color × ℕ)) (a : α) (r : Tree α (Color × ℕ))
    (hinvh_l : sinvh l) (hinvh_r : sinvh r) (hinvc2 : sinvc2 l) (hinvc : sinvc r)
    (hbh : sbh l = sbh r) :
    sinvc (sbaliL l a r) ∧ sinvh (sbaliL l a r) ∧ sbh (sbaliL l a r) = sbh l + 1 := by
  rcases l with _ | ⟨_ | ⟨_, ⟨_, _ | _, _⟩, _⟩, ⟨_, _ | _, _⟩, _ | ⟨_, ⟨_, _ | _, _⟩, _⟩⟩ <;>
    grind [sbaliL, sinvc, sinvc2, sinvh, sbh, scol, sR, sB]

/-- Invariants for `sbaliR` (Isabelle `inv_baliR`). -/
public theorem sbaliR_inv (l : Tree α (Color × ℕ)) (a : α) (r : Tree α (Color × ℕ))
    (hinvh_l : sinvh l) (hinvh_r : sinvh r) (hinvc : sinvc l) (hinvc2 : sinvc2 r)
    (hbh : sbh l = sbh r) :
    sinvc (sbaliR l a r) ∧ sinvh (sbaliR l a r) ∧ sbh (sbaliR l a r) = sbh l + 1 := by
  rcases r with _ | ⟨_ | ⟨_, ⟨_, _ | _, _⟩, _⟩, ⟨_, _ | _, _⟩, _ | ⟨_, ⟨_, _ | _, _⟩, _⟩⟩ <;>
    grind [sbaliR, sinvc, sinvc2, sinvh, sbh, scol, sR, sB]



/-- `set` for `sR` / `sB` (both are single `Node`s). -/
public theorem set_sR (l : Tree α (Color × ℕ)) (a : α) (r : Tree α (Color × ℕ)) :
    set_tree (sR l a r) = set_tree l ∪ {a} ∪ set_tree r := rfl

public theorem set_sB (l : Tree α (Color × ℕ)) (a : α) (r : Tree α (Color × ℕ)) :
    set_tree (sB l a r) = set_tree l ∪ {a} ∪ set_tree r := rfl

/-- `sbh` / `scol` of `sR` / `sB` (definitional). -/
public theorem sbh_sR (l : Tree α (Color × ℕ)) (a : α) (r : Tree α (Color × ℕ)) :
    sbh (sR l a r) = sbh l := rfl

public theorem sbh_sB (l : Tree α (Color × ℕ)) (a : α) (r : Tree α (Color × ℕ)) :
    sbh (sB l a r) = sbh l + 1 := rfl

public theorem scol_sR (l : Tree α (Color × ℕ)) (a : α) (r : Tree α (Color × ℕ)) :
    scol (sR l a r) = .Red := rfl

public theorem scol_sB (l : Tree α (Color × ℕ)) (a : α) (r : Tree α (Color × ℕ)) :
    scol (sB l a r) = .Black := rfl

/-- `sinvc` / `sinvh` of `sB` / `sR` (helpers for `blacken` / `join`). -/
public theorem sinvc_sB {l r : Tree α (Color × ℕ)} {a : α} (hl : sinvc l) (hr : sinvc r) :
    sinvc (sB l a r) := by
  refine ⟨?_, hl, hr⟩
  intro h
  simp at h

public theorem sinvh_sB {l r : Tree α (Color × ℕ)} {a : α} (hl : sinvh l) (hr : sinvh r)
    (hb : sbh l = sbh r) : sinvh (sB l a r) :=
  ⟨hb, rfl, hl, hr⟩

public theorem sinvc_sR {l r : Tree α (Color × ℕ)} {a : α}
    (hc : scol l = .Black ∧ scol r = .Black) (hl : sinvc l) (hr : sinvc r) :
    sinvc (sR l a r) :=
  ⟨fun _ => hc, hl, hr⟩

public theorem sinvh_sR {l r : Tree α (Color × ℕ)} {a : α} (hl : sinvh l) (hr : sinvh r)
    (hb : sbh l = sbh r) : sinvh (sR l a r) :=
  ⟨hb, rfl, hl, hr⟩

/-- `sinvc` implies `sinvc2` (mirror of `invc2_of_invc`). -/
public theorem sinvc2_of_sinvc (t : Tree α (Color × ℕ)) (h : sinvc t) : sinvc2 t := by
  cases t with
  | Leaf => trivial
  | Node l kv r => exact ⟨h.2.1, h.2.2⟩

/-- `joinL` for stored black heights (`StronglyJoinableRBT.joinL`): descend
the left spine of `r` while `sbh r > sbh l`, rebalancing with `sbaliL`
at black nodes and `sR` at red nodes. -/
public def sjoinL : Tree α (Color × ℕ) → α → Tree α (Color × ℕ) → Tree α (Color × ℕ)
  | l, x, r =>
    if sbh r ≤ sbh l then sR l x r
    else match r with
      | .Leaf => sR l x .Leaf
      | .Node l' (x', (c, _)) r' =>
        if c = .Black then sbaliL (sjoinL l x l') x' r' else sR (sjoinL l x l') x' r'
termination_by l x r => r

/-- `joinR` for stored black heights (mirror of `sjoinL`). -/
public def sjoinR : Tree α (Color × ℕ) → α → Tree α (Color × ℕ) → Tree α (Color × ℕ)
  | l, x, r =>
    if sbh l ≤ sbh r then sR l x r
    else match l with
      | .Leaf => sR .Leaf x r
      | .Node l' (x', (c, _)) r' =>
        if c = .Black then sbaliR l' x' (sjoinR r' x r) else sR l' x' (sjoinR r' x r)
termination_by l x r => l

/-- `blacken`: paint the root black, but only when it is red with a red
child (`StronglyJoinableRBT.blacken`). -/
public def sblacken : Tree α (Color × ℕ) → Tree α (Color × ℕ)
  | .Node l (a, (.Red, h)) r =>
    if scol l = .Red ∨ scol r = .Red then sB l a r else .Node l (a, (.Red, h)) r
  | t => t

/-- `join` for stored black heights: descend into the taller side and
`blacken`, or combine two equal-height inputs with `sR` (both black)
resp. `sB` (otherwise). -/
public def sjoin (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ)) :
    Tree α (Color × ℕ) :=
  if sbh r < sbh l then sblacken (sjoinR l x r)
  else if sbh l < sbh r then sblacken (sjoinL l x r)
  else if scol l = .Black ∧ scol r = .Black then sR l x r else sB l x r

/-- `set` for `sjoinL` (Isabelle `set_joinL`). -/
public theorem set_sjoinL (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ)) :
    set_tree (sjoinL l x r) = set_tree l ∪ {x} ∪ set_tree r := by
  fun_induction sjoinL l x r <;> grind [set_tree, set_sbaliL, sR]

/-- `set` for `sjoinR` (Isabelle `set_joinR`). -/
public theorem set_sjoinR (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ)) :
    set_tree (sjoinR l x r) = set_tree l ∪ {x} ∪ set_tree r := by
  fun_induction sjoinR l x r <;> grind [set_tree, set_sbaliR, sR]

/-- `bst` for `sjoinL` (Isabelle `bst_joinL`). -/
public theorem bst_sjoinL [LinearOrder α] (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ))
    (b : Color × ℕ) (h : bst (Tree.Node l (x, b) r)) : bst (sjoinL l x r) := by
  fun_induction sjoinL l x r with
  | case1 | case2 => exact h
  | case3 _ x _ x' | case4 _ x _ x' =>
    have hx : x < x' := h.2.2.2 x' (by simp)
    grind [bst, bst_sbaliL, set_sjoinL, set_tree, sR]

/-- `bst` for `sjoinR` (Isabelle `bst_joinR`). -/
public theorem bst_sjoinR [LinearOrder α] (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ))
    (b : Color × ℕ) (h : bst (Tree.Node l (x, b) r)) : bst (sjoinR l x r) := by
  fun_induction sjoinR l x r with
  | case1 | case2 => exact h
  | case3 x _ _ x' | case4 x _ _ x' =>
    have hx : x' < x := h.2.2.1 x' (by simp)
    grind [bst, bst_sbaliR, set_sjoinR, set_tree, sR]

/-- Color of `sjoinL`: a red root is passed upwards unchanged
(Isabelle `col_joinL`). -/
public theorem col_sjoinL (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ))
    (hbh : sbh l < sbh r) (hcol : scol r = .Red) : scol (sjoinL l x r) = .Red := by
  fun_cases sjoinL l x r <;> grind [scol, sR]

/-- Color of `sjoinR` (Isabelle `col_joinR`). -/
public theorem col_sjoinR (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ))
    (hbh : sbh r < sbh l) (hcol : scol l = .Red) : scol (sjoinR l x r) = .Red := by
  fun_cases sjoinR l x r <;> grind [scol, sR]

/-- Invariants for `sjoinL` (Isabelle `inv_joinL`). -/
public theorem inv_sjoinL (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ))
    (hinvc_l : sinvc l) (hinvc_r : sinvc r) (hinvh_l : sinvh l) (hinvh_r : sinvh r)
    (hbh : sbh l ≤ sbh r) :
    sinvc2 (sjoinL l x r) ∧ (sbh l ≠ sbh r ∧ scol r = .Black → sinvc (sjoinL l x r))
      ∧ sinvh (sjoinL l x r) ∧ sbh (sjoinL l x r) = sbh r := by
  fun_induction sjoinL l x r with
  | case1 | case2 => grind [sinvc, sinvc2, sinvh, sbh, sR]
  | case3 => grind [sinvc, sinvh, sbh, sbaliL_inv, sinvc2_of_sinvc]
  | case4 _ _ _ _ c => cases c <;> grind [sinvc, sinvc2, sinvh, sbh, scol, sR]

/-- Invariants for `sjoinR` (Isabelle `inv_joinR`). -/
public theorem inv_sjoinR (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ))
    (hinvc_l : sinvc l) (hinvc_r : sinvc r) (hinvh_l : sinvh l) (hinvh_r : sinvh r)
    (hbh : sbh r ≤ sbh l) :
    sinvc2 (sjoinR l x r) ∧ (sbh l ≠ sbh r ∧ scol l = .Black → sinvc (sjoinR l x r))
      ∧ sinvh (sjoinR l x r) ∧ sbh (sjoinR l x r) = sbh l := by
  fun_induction sjoinR l x r with
  | case1 | case2 => grind [sinvc, sinvc2, sinvh, sbh, sR]
  | case3 => grind [sinvc, sinvh, sbh, sbaliR_inv, sinvc2_of_sinvc]
  | case4 _ _ _ _ c => cases c <;> grind [sinvc, sinvc2, sinvh, sbh, scol, sR]

/-- `set` for `sblacken` (Isabelle `set_blacken`). -/
public theorem set_sblacken (t : Tree α (Color × ℕ)) : set_tree (sblacken t) = set_tree t := by
  fun_cases sblacken t <;> rfl

/-- `bst` for `sblacken` (Isabelle `bst_blacken`). -/
public theorem bst_sblacken [LinearOrder α] (t : Tree α (Color × ℕ)) :
    bst (sblacken t) = bst t := by
  fun_cases sblacken t <;> rfl

/-- Invariants for `sblacken` (Isabelle `inv_blacken`). -/
public theorem inv_sblacken (t : Tree α (Color × ℕ)) (h2 : sinvc2 t) (hh : sinvh t) :
    sinvc (sblacken t) ∧ sinvh (sblacken t) := by
  rcases t with _ | ⟨l, ⟨a, _ | _, k⟩, r⟩
  · exact ⟨trivial, trivial⟩
  · by_cases hc : scol l = .Red ∨ scol r = .Red
    · simpa only [sblacken, ite_eq_left hc] using
        And.intro (sinvc_sB h2.1 h2.2) (sinvh_sB hh.2.2.1 hh.2.2.2 hh.1)
    · simp only [sblacken, ite_eq_right hc]
      refine ⟨⟨fun _ => ?_, h2⟩, hh⟩
      cases hl : scol l <;> cases hr : scol r <;> simp_all
  · exact ⟨⟨nofun, h2⟩, hh⟩

/-- `sblacken` is the identity on already-`sinvc` trees (Isabelle `blacken_id`). -/
public theorem sblacken_id (t : Tree α (Color × ℕ)) (h : sinvc t) : sblacken t = t := by
  fun_cases sblacken t <;> grind [sinvc]

/-- `set` for `sjoin` (Isabelle `set_join`). -/
public theorem set_sjoin (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ)) :
    set_tree (sjoin l x r) = set_tree l ∪ {x} ∪ set_tree r := by
  fun_cases sjoin l x r <;> simp only [set_sblacken, set_sjoinR, set_sjoinL, set_sR, set_sB]

/-- `bst` for `sjoin` (Isabelle `bst_join`). -/
public theorem bst_sjoin [LinearOrder α] (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ))
    (b : Color × ℕ) (h : bst (Tree.Node l (x, b) r)) : bst (sjoin l x r) := by
  fun_cases sjoin l x r with
  | case1 => exact (bst_sblacken _).mpr (bst_sjoinR l x r b h)
  | case2 => exact (bst_sblacken _).mpr (bst_sjoinL l x r b h)
  | case3 | case4 => exact h

/-- Invariants for `sjoin` (Isabelle `inv_join`). -/
public theorem inv_sjoin (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ))
    (hinv_l : srbt l) (hinv_r : srbt r) : srbt (sjoin l x r) := by
  fun_cases sjoin l x r with
  | case1 h =>
    obtain ⟨hc, -, hh, -⟩ := inv_sjoinR l x r hinv_l.1 hinv_r.1 hinv_l.2 hinv_r.2 h.le
    exact inv_sblacken _ hc hh
  | case2 _ h =>
    obtain ⟨hc, -, hh, -⟩ := inv_sjoinL l x r hinv_l.1 hinv_r.1 hinv_l.2 hinv_r.2 h.le
    exact inv_sblacken _ hc hh
  | case3 _ _ h =>
    exact ⟨sinvc_sR h hinv_l.1 hinv_r.1, sinvh_sR hinv_l.2 hinv_r.2 (by omega)⟩
  | case4 => exact ⟨sinvc_sB hinv_l.1 hinv_r.1, sinvh_sB hinv_l.2 hinv_r.2 (by omega)⟩

/-- Node count for `sjoinL` (Isabelle `size_joinL`). -/
public theorem tsize_sjoinL (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ)) :
    tsize (sjoinL l x r) = tsize l + tsize r + 1 := by
  fun_induction sjoinL l x r <;> grind [tsize, tsize_sbaliL, sR]

/-- Node count for `sjoinR` (Isabelle `size_joinR`). -/
public theorem tsize_sjoinR (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ)) :
    tsize (sjoinR l x r) = tsize l + tsize r + 1 := by
  fun_induction sjoinR l x r <;> grind [tsize, tsize_sbaliR, sR]

/-- Node count for `sblacken` (Isabelle `size_blacken`). -/
public theorem tsize_sblacken (t : Tree α (Color × ℕ)) : tsize (sblacken t) = tsize t := by
  fun_cases sblacken t <;> rfl

/-- Node count for `sjoin` (Isabelle `join_size`). -/
public theorem tsize_sjoin (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ)) :
    tsize (sjoin l x r) = tsize l + tsize r + 1 := by
  fun_cases sjoin l x r with
  | case1 => rw [tsize_sblacken, tsize_sjoinR]
  | case2 => rw [tsize_sblacken, tsize_sjoinL]
  | case3 | case4 => rfl

/-- The stored-height red–black `JoinData` instance (`Set2_Join`, `tree_rb`). -/
public def sjoinData [LinearOrder α] : JoinData α (Color × ℕ) where
  join := sjoin
  inv := srbt
  inv_leaf := ⟨trivial, trivial⟩
  set_join := fun l x r => set_sjoin l x r
  bst_join := fun l x b r h => bst_sjoin l x r b h
  inv_join := fun l x r hinv_l hinv_r => inv_sjoin l x r hinv_l hinv_r
  inv_node := fun l kv r h => ⟨⟨h.1.2.1, h.2.2.2.1⟩, ⟨h.1.2.2, h.2.2.2.2⟩⟩



/-- The rank of a stored-height red–black tree (AFP `rk`): twice the stored
black height, plus one for a red root. -/
public def srk (t : Tree α (Color × ℕ)) : ℕ := 2 * sbh t + (if scol t = .Red then 1 else 0)

/-- The rank is sandwiched between `2 * sbh t` and `2 * sbh t + 1`. -/
public theorem srk_bounds (t : Tree α (Color × ℕ)) :
    2 * sbh t ≤ srk t ∧ srk t ≤ 2 * sbh t + 1 := by
  unfold srk
  split <;> omega

/-- Rank of a black-rooted tree. -/
public theorem srk_of_scol_black (t : Tree α (Color × ℕ)) (h : scol t = .Black) :
    srk t = 2 * sbh t := by
  simp [srk, h]

/-- Rank of a red-rooted tree. -/
public theorem srk_of_scol_red (t : Tree α (Color × ℕ)) (h : scol t = .Red) :
    srk t = 2 * sbh t + 1 := by
  simp [srk, h]

/-- The balancing rule for the rank (AFP `rk_children`): the rank of a
well-formed node is at least one more than the max of the children's
ranks, and at most two more than the min. -/
public theorem srk_children {l r : Tree α (Color × ℕ)} {a : α} {c : Color} {hst : ℕ}
    (h : srbt (Tree.Node l (a, (c, hst)) r)) :
    max (srk l) (srk r) + 1 ≤ srk (Tree.Node l (a, (c, hst)) r) ∧
    srk (Tree.Node l (a, (c, hst)) r) ≤ min (srk l) (srk r) + 2 := by
  obtain ⟨⟨hc, -⟩, hb, hh, -⟩ := h
  cases c <;> grind [srk, sbh, scol]

/-- Every well-formed stored-height red–black tree satisfies the balancing
rule (AFP `rule_bal`). -/
public theorem srbt_rule_bal (t : Tree α (Color × ℕ)) (h : srbt t) :
    balancedOf (fun t => (srk t : ℝ)) 1 2 t := by
  induction t with
  | Leaf => trivial
  | Node l kv r ihl ihr =>
    obtain ⟨a, ch⟩ := kv
    obtain ⟨c, hst⟩ := ch
    have hchildren := srk_children h
    show max ((srk l : ℝ)) ((srk r : ℝ)) + 1 ≤ (srk (Tree.Node l (a, (c, hst)) r) : ℝ) ∧
      (srk (Tree.Node l (a, (c, hst)) r) : ℝ) ≤ min ((srk l : ℝ)) ((srk r : ℝ)) + 2 ∧
      balancedOf (fun t => (srk t : ℝ)) 1 2 l ∧ balancedOf (fun t => (srk t : ℝ)) 1 2 r
    refine ⟨by exact_mod_cast hchildren.1, by exact_mod_cast hchildren.2,
      ihl ⟨h.1.2.1, h.2.2.2.1⟩, ihr ⟨h.1.2.2, h.2.2.2.2⟩⟩

/-- Rank of `sblacken` (AFP `rk_blacken`). -/
public theorem srk_sblacken (t : Tree α (Color × ℕ)) (h : sinvh t) :
    srk t ≤ srk (sblacken t) ∧ srk (sblacken t) ≤ 2 * sbh t + 2 := by
  fun_cases sblacken t <;> grind [sinvh, sbh, scol, sB, srk]

/-- If `small` has smaller black height than `big`, and `t` satisfies `sinvh`, has the black
height of `big`, is red whenever `big` is red and satisfies `sinvc` whenever `big` is black,
then `srk (sblacken t)` lies between `max (srk big) (srk small)` and that maximum plus one.
This is the rank argument shared by `sblacken (sjoinR …)` and `sblacken (sjoinL …)`. -/
private theorem srk_sblacken_join {t big small : Tree α (Color × ℕ)} (hsm : sbh small < sbh big)
    (hinvh : sinvh t) (hbh : sbh t = sbh big) (hred : scol big = .Red → scol t = .Red)
    (hblack : scol big = .Black → sinvc t) :
    max (srk big) (srk small) ≤ srk (sblacken t) ∧
    srk (sblacken t) ≤ max (srk big) (srk small) + 1 := by
  have hsrk_t : srk t = 2 * sbh big + (if scol t = .Red then 1 else 0) := by
    simp only [srk]
    rw [hbh]
  have hsrk_small : srk small ≤ 2 * sbh big := by
    have hb2 := (srk_bounds small).2
    omega
  have hbl := srk_sblacken t hinvh
  cases hc : scol big with
  | Red =>
    have hsrk_big : srk big = 2 * sbh big + 1 := srk_of_scol_red big hc
    rw [hred hc] at hsrk_t
    simp only [ite_true] at hsrk_t
    constructor <;> omega
  | Black =>
    have hsrk_big : srk big = 2 * sbh big := srk_of_scol_black big hc
    rw [sblacken_id t (hblack hc)]
    have hif : (if scol t = .Red then (1:ℕ) else 0) ≤ 1 := by
      split <;> omega
    constructor <;> omega

/-- Rank of `blacken (joinR …)` (AFP `rk_joinR`). -/
public theorem srk_sjoinR (l r : Tree α (Color × ℕ)) (x : α) (hl : srbt l) (hr : srbt r)
    (hbh : sbh r < sbh l) :
    max (srk l) (srk r) ≤ srk (sblacken (sjoinR l x r)) ∧
    srk (sblacken (sjoinR l x r)) ≤ max (srk l) (srk r) + 1 := by
  obtain ⟨hinvc2_j, hcond_j, hinvh_j, hbh_j⟩ :=
    inv_sjoinR l x r hl.1 hr.1 hl.2 hr.2 (le_of_lt hbh)
  exact srk_sblacken_join hbh hinvh_j hbh_j (col_sjoinR l x r hbh)
    (fun hc => hcond_j ⟨by omega, hc⟩)

/-- Rank of `blacken (joinL …)` (AFP `rk_joinL`). -/
public theorem srk_sjoinL (l r : Tree α (Color × ℕ)) (x : α) (hl : srbt l) (hr : srbt r)
    (hbh : sbh l < sbh r) :
    max (srk l) (srk r) ≤ srk (sblacken (sjoinL l x r)) ∧
    srk (sblacken (sjoinL l x r)) ≤ max (srk l) (srk r) + 1 := by
  obtain ⟨hinvc2_j, hcond_j, hinvh_j, hbh_j⟩ :=
    inv_sjoinL l x r hl.1 hr.1 hl.2 hr.2 (le_of_lt hbh)
  rw [max_comm (srk l) (srk r)]
  exact srk_sblacken_join hbh hinvh_j hbh_j (col_sjoinL l x r hbh)
    (fun hc => hcond_j ⟨by omega, hc⟩)

/-- Rank of `join` (AFP `rk_join`). -/
public theorem srk_sjoin (l r : Tree α (Color × ℕ)) (x : α) (hl : srbt l) (hr : srbt r) :
    max (srk l) (srk r) ≤ srk (sjoin l x r) ∧
    srk (sjoin l x r) ≤ max (srk l) (srk r) + 1 := by
  fun_cases sjoin l x r with
  | case1 h => exact srk_sjoinR l r x hl hr h
  | case2 _ h => exact srk_sjoinL l r x hl hr h
  | case3 h1 h2 h3 =>
    have e : srk (sR l x r) = 2 * sbh l + 1 := rfl
    rw [e, srk_of_scol_black l h3.1, srk_of_scol_black r h3.2]
    omega
  | case4 h1 h2 h3 =>
    have e : srk (sB l x r) = 2 * (sbh l + 1) := rfl
    rw [e]
    cases hl : scol l <;> cases hr : scol r <;> simp_all only [srk] <;> grind

/-- Monotonicity rule for the rank (AFP `rule_mono`). -/
public theorem srbt_rule_mono {l r : Tree α (Color × ℕ)} {a : α} (hl : srbt l) (hr : srbt r) :
    max ((srk l : ℝ)) ((srk r : ℝ)) ≤ (srk (sjoin l a r) : ℝ) := by
  exact_mod_cast (srk_sjoin l r a hl hr).1

/-- Submodularity rule for the rank (AFP `rule_sub`). -/
public theorem srbt_rule_sub {l' l r' r : Tree α (Color × ℕ)} {a : α} {b : Color × ℕ} {x : ℝ}
    (h1 : (srk l' : ℝ) ≤ (srk l : ℝ) + x) (h2 : (srk r' : ℝ) ≤ (srk r : ℝ) + x)
    (hl' : srbt l') (hr' : srbt r') (hnode : srbt (Tree.Node l (a, b) r)) :
    (srk (sjoin l' a r') : ℝ) ≤ (srk (Tree.Node l (a, b) r) : ℝ) + x := by
  obtain ⟨c, hst⟩ := b
  have hub : (srk (sjoin l' a r') : ℝ) ≤ max ((srk l' : ℝ)) ((srk r' : ℝ)) + 1 := by
    exact_mod_cast (srk_sjoin l' r' a hl' hr').2
  have hmax : max ((srk l' : ℝ)) ((srk r' : ℝ)) ≤ max ((srk l : ℝ)) ((srk r : ℝ)) + x := by
    apply max_le
    · calc (srk l' : ℝ) ≤ (srk l : ℝ) + x := h1
        _ ≤ max ((srk l : ℝ)) ((srk r : ℝ)) + x := by
            exact add_le_add (le_max_left _ _) (le_refl x)
    · calc (srk r' : ℝ) ≤ (srk r : ℝ) + x := h2
        _ ≤ max ((srk l : ℝ)) ((srk r : ℝ)) + x := by
            exact add_le_add (le_max_right _ _) (le_refl x)
  have hchild : max ((srk l : ℝ)) ((srk r : ℝ)) + 1 ≤
      (srk (Tree.Node l (a, (c, hst)) r) : ℝ) := by
    exact_mod_cast (srk_children hnode).1
  linarith

/-- Timing function for `sjoinL` (AFP `T_joinL`): every invocation, the
stopping one included, costs one, as AFP's `time_fun` charges every call;
the helpers `sbh` / `scol` / `sbaliL` cost 0. -/
public def TsjoinL : Tree α (Color × ℕ) → α → Tree α (Color × ℕ) → ℕ
  | l, x, r =>
    if sbh r ≤ sbh l then 1
    else match r with
      | .Leaf => 1
      | .Node l' (x', (c, _)) r' => TsjoinL l x l' + 1
termination_by l x r => r

/-- Timing function for `sjoinR` (AFP `T_joinR`, mirror of `TsjoinL`):
every invocation, the stopping one included, costs one. -/
public def TsjoinR : Tree α (Color × ℕ) → α → Tree α (Color × ℕ) → ℕ
  | l, x, r =>
    if sbh l ≤ sbh r then 1
    else match l with
      | .Leaf => 1
      | .Node l' (x', (c, _)) r' => TsjoinR r' x r + 1
termination_by l x r => l

/-- Timing function for `sjoin` (AFP `T_join`): the `sblacken` and the
equal-height case cost 0. -/
public def Tsjoin (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ)) : ℕ :=
  if sbh r < sbh l then TsjoinR l x r
  else if sbh l < sbh r then TsjoinL l x r
  else 0

/-- Bound for `TsjoinL` (AFP `T_joinL`). -/
public theorem TsjoinL_bound (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ))
    (hinvc_r : sinvc r) (hinvh_r : sinvh r) (hbh : sbh l ≤ sbh r) :
    TsjoinL l x r + 2 * sbh l ≤ 2 * sbh r + 1 + (if scol r = .Red then 1 else 0) := by
  fun_induction TsjoinL l x r with
  | case1 => omega
  | case2 => grind [sbh]
  | case3 _ _ _ _ c => cases c <;> grind [sinvc, sinvh, sbh, scol]

/-- Bound for `TsjoinR` (AFP `T_joinR`). -/
public theorem TsjoinR_bound (l : Tree α (Color × ℕ)) (x : α) (r : Tree α (Color × ℕ))
    (hinvc_l : sinvc l) (hinvh_l : sinvh l) (hbh : sbh r ≤ sbh l) :
    TsjoinR l x r + 2 * sbh r ≤ 2 * sbh l + 1 + (if scol l = .Red then 1 else 0) := by
  fun_induction TsjoinR l x r with
  | case1 => omega
  | case2 => grind [sbh]
  | case3 _ _ _ _ c => cases c <;> grind [sinvc, sinvh, sbh, scol]

/-- Cost rule, right-heavy case (AFP `rule_cost_R`). -/
public theorem srbt_rule_cost_R (l r : Tree α (Color × ℕ)) (x : α) (hl : srbt l)
    (hbh : sbh r < sbh l) : Tsjoin l x r + srk r ≤ srk l + 2 := by
  have hT : Tsjoin l x r = TsjoinR l x r := by simp [Tsjoin, hbh]
  have hB := TsjoinR_bound l x r hl.1 hl.2 hbh.le
  have hb := (srk_bounds r).2
  unfold srk at *
  omega

/-- Cost rule, left-heavy case (AFP `rule_cost_L`). -/
public theorem srbt_rule_cost_L (l r : Tree α (Color × ℕ)) (x : α) (hr : srbt r)
    (hbh : sbh l < sbh r) : Tsjoin l x r + srk l ≤ srk r + 2 := by
  have hT : Tsjoin l x r = TsjoinL l x r := by simp [Tsjoin, hbh, hbh.le]
  have hB := TsjoinL_bound l x r hr.1 hr.2 hbh.le
  have hb := (srk_bounds l).2
  unfold srk at *
  omega

/-- Cost rule, equal-height case (AFP `rule_cost_EQ`). -/
public theorem srbt_rule_cost_EQ (l r : Tree α (Color × ℕ)) (x : α) (h : sbh l = sbh r) :
    Tsjoin l x r = 0 := by
  simp [Tsjoin, show ¬ sbh r < sbh l by omega, show ¬ sbh l < sbh r by omega]

/-- The cost rule (AFP `rule_cost`): `Tsjoin` is bounded by `2 + |rk l - rk r|`. -/
public theorem srbt_rule_cost (l r : Tree α (Color × ℕ)) (x : α) (hl : srbt l) (hr : srbt r) :
    (Tsjoin l x r : ℝ) ≤ 2 + |(srk l : ℝ) - (srk r : ℝ)| := by
  rcases lt_trichotomy (sbh r) (sbh l) with h1 | h1 | h1
  · have hR : (Tsjoin l x r : ℝ) + (srk r : ℝ) ≤ (srk l : ℝ) + 2 := by
      exact_mod_cast srbt_rule_cost_R l r x hl h1
    have habs : (srk l : ℝ) - (srk r : ℝ) ≤ |(srk l : ℝ) - (srk r : ℝ)| :=
      le_abs_self _
    linarith
  · have hEQ : Tsjoin l x r = 0 := srbt_rule_cost_EQ l r x h1.symm
    rw [hEQ]
    push_cast
    have habs : (0:ℝ) ≤ |(srk l : ℝ) - (srk r : ℝ)| := abs_nonneg _
    linarith
  · have hL : (Tsjoin l x r : ℝ) + (srk l : ℝ) ≤ (srk r : ℝ) + 2 := by
      exact_mod_cast srbt_rule_cost_L l r x hr h1
    have habs : -((srk l : ℝ) - (srk r : ℝ)) ≤ |(srk l : ℝ) - (srk r : ℝ)| :=
      neg_le_abs _
    linarith

/-- The stored-height red–black `StronglyJoinableData` instance
(`StronglyJoinable`, `tree_rb`). -/
public def sStronglyJoinable [LinearOrder α] : StronglyJoinableData α (Color × ℕ) where
  toJoinData := sjoinData
  rank := fun t => (srk t : ℝ)
  c_l := 1
  c_u := 2
  c_vals := ⟨by norm_num, by norm_num, by norm_num⟩
  rank_leaf := by simp [srk, sbh, scol]
  inv_balanced := fun t h => srbt_rule_bal t h
  T_join := Tsjoin
  k₀ := 2
  k₁ := 1
  rule_mono := by
    intro l r a hl hr
    exact_mod_cast (srk_sjoin l r a hl hr).1
  rule_sub := by
    intro l' l r' r a b x h1 h2 hl' hr' hnode
    exact srbt_rule_sub h1 h2 hl' hr' hnode
  join_size := by
    intro l r a hl hr
    exact tsize_sjoin l a r
  rule_cost := by
    intro l r a hl hr
    rw [one_mul]
    exact srbt_rule_cost l r a hl hr
  k₀_nonneg := by norm_num
  k₁_nonneg := by norm_num

end JoinableBinarySearchTree

end Cslib.Algorithms.Lean
