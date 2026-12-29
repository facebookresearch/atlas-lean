/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SplayTree.BottomUp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Range

/-!
# Sequential access in splay trees takes linear time

Accessing the keys `1, …, n` of a binary search tree in increasing order by standard bottom-up
splaying performs at most `23 * n` single rotations in total, from any initial tree.

## Main statements

* `Cslib.Algorithms.Lean.SplayTree.sequential_access_rotations_le`: the bound `23 * n`, for every
  binary tree whose inorder traversal is `1, …, n`.
* `Cslib.Algorithms.Lean.SplayTree.sequential_access_linear`: the sequential access theorem, a
  bound `C * n` with a uniform constant `C`.

## Implementation notes

After the first access the root holds the last accessed key `i`, and key `i + 1` is the leftmost
node of the right subtree `R` of the root. Accessing it costs the number of nodes on the left
spine of `R` (one less for the first access, where the whole tree plays the role of `R`). The new
right subtree of the root is `step R`: the accessed node leaves `R`, its right subtree takes its
place, and the other nodes of the spine are paired from the bottom as the zig-zig steps pair
them. This reduction does not depend on the keys, so the amortized analysis runs on trees whose
keys are colors.

The potential adapts the coloring argument of Kakimura and Terai, who describe their coloring as
a simplification of Elmasry's (§3.2, p. 5). A node is colored once it has been on the left or
right spine of the right subtree of the root. For a tree `T`, `gv T` is the length of the longest
colored initial segment of the right spine of `T`. A colored node off the right spine, with
subtrees `A` and `B`, has potential `phi (gv A) (gv B + 1)`, where `phi h g = h * h + bonus h g`;
an uncolored node has potential `18`, and the nodes on the right spine have potential `0`. The
initial potential is at most `18 * n`, and each access performs at most `5` rotations more than
the decrease of the potential.

## References

* [R. E. Tarjan, *Sequential access in splay trees takes linear time*][tarjan1985sequential]
* [N. Kakimura and Y. Terai, *A Refined Analysis of the Sequential Access Theorem for Splay
  Trees* (§3.2)][kakimura2026refined]
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SplayTree

open BinarySearchTree

/-- The number of nodes on the left spine. -/
private def spineLen {α : Type*} : BinaryTree α → Nat
  | .nil => 0
  | .node _ l _ => spineLen l + 1

/-- Pairs the left-spine frames `fs`, nearest first, above `acc` as bottom-up splaying does:
each pair becomes a node with its partner as right child, and a last unpaired frame stays on
top. -/
private def pairUp {α : Type*} : BinaryTree α → List (α × BinaryTree α) → BinaryTree α
  | acc, [] => acc
  | acc, [(p, pr)] => .node p acc pr
  | acc, (p, pr) :: (g, gr) :: rest => pairUp (.node p acc (.node g pr gr)) rest

/-- Removes the leftmost node of `X`, whose left-spine frames are followed by `fs`, and pairs
all these frames above the right subtree of the removed node. -/
private def popMin {α : Type*} : BinaryTree α → List (α × BinaryTree α) → BinaryTree α
  | .nil, fs => pairUp .nil fs
  | .node _ .nil r, fs => pairUp r fs
  | .node k (.node k' l' r') r, fs => popMin (.node k' l' r') ((k, r) :: fs)

/-- Left-spine frames as a search path. -/
private def toPath {α : Type*} (fs : List (α × BinaryTree α)) : List (BottomUpFrame α) :=
  fs.map fun p => .left p.1 p.2

private theorem splayAux_toPath {α : Type*} (x : α) :
    ∀ (A : BinaryTree α) (gs : List (α × BinaryTree α)),
      bottomUpSplayAux x .nil A (toPath gs) = (.node x .nil (pairUp A gs), gs.length)
  | _, [] => by simp [toPath, bottomUpSplayAux, pairUp]
  | _, [(p, pr)] => by simp [toPath, bottomUpSplayAux, pairUp]
  | A, (p, pr) :: (g, gr) :: rest => by
      have ih := splayAux_toPath x (.node p A (.node g pr gr)) rest
      simp only [toPath] at ih ⊢
      simp [bottomUpSplayAux, pairUp, ih]

private theorem splayAux_toPath_right {α : Type*} (x i : α) (L : BinaryTree α) :
    ∀ (A : BinaryTree α) (gs : List (α × BinaryTree α)),
      bottomUpSplayAux x .nil A (toPath gs ++ [.right i L]) =
        (.node x (.node i L .nil) (pairUp A gs), gs.length + 1)
  | _, [] => by simp [toPath, bottomUpSplayAux, pairUp]
  | _, [(p, pr)] => by simp [toPath, bottomUpSplayAux, pairUp]
  | A, (p, pr) :: (g, gr) :: rest => by
      have ih := splayAux_toPath_right x i L (.node p A (.node g pr gr)) rest
      simp only [toPath] at ih ⊢
      simp [bottomUpSplayAux, pairUp, ih]

private theorem search_found {α : Type*} [LinearOrder α] (x : α) (l r : BinaryTree α)
    (path : List (BottomUpFrame α)) :
    bottomUpSearch x (.node x l r) path = (.node x l r, path) := by
  rw [bottomUpSearch.eq_def]
  simp

private theorem search_left {α : Type*} [LinearOrder α] {x k : α} (h : x < k) (k' : α)
    (l' r' r : BinaryTree α) (path : List (BottomUpFrame α)) :
    bottomUpSearch x (.node k (.node k' l' r') r) path =
      bottomUpSearch x (.node k' l' r') (.left k r :: path) := by
  rw [bottomUpSearch.eq_def]
  simp [ne_of_lt h, h]

private theorem search_right {α : Type*} [LinearOrder α] {x k : α} (h : k < x)
    (L : BinaryTree α) (k' : α) (l' r' : BinaryTree α) (path : List (BottomUpFrame α)) :
    bottomUpSearch x (.node k L (.node k' l' r')) path =
      bottomUpSearch x (.node k' l' r') (.right k L :: path) := by
  rw [bottomUpSearch.eq_def]
  simp [ne_of_gt h, not_lt_of_gt h]

private theorem search_spine (x : Nat) :
    ∀ (X : BinaryTree Nat) (fs : List (Nat × BinaryTree Nat))
      (path : List (BottomUpFrame Nat)),
      X ≠ .nil → (inorder X).Pairwise (· < ·) → (inorder X).head? = some x →
      ∃ A gs, bottomUpSearch x X (toPath fs ++ path) = (.node x .nil A, toPath gs ++ path) ∧
        popMin X fs = pairUp A gs ∧ gs.length + 1 = spineLen X + fs.length := by
  intro X
  induction X with
  | nil => exact fun _ _ h => absurd rfl h
  | node k l r ihl _ =>
    intro fs path _ hsort hhead
    cases l with
    | nil =>
      simp only [inorder_node, inorder_nil, List.nil_append, List.head?_cons,
        Option.some.injEq] at hhead
      subst hhead
      exact ⟨r, fs, search_found _ _ _ _, by simp [popMin], by simp [spineLen, Nat.add_comm]⟩
    | node k' l' r' =>
      have hne : inorder (.node k' l' r') ≠ [] := by simp
      rw [inorder_node, List.pairwise_append] at hsort
      have hhead' : (inorder (.node k' l' r')).head? = some x := by
        rw [inorder_node] at hhead
        rwa [List.head?_append_of_ne_nil _ hne] at hhead
      have hxl : x ∈ inorder (.node k' l' r') := List.mem_of_mem_head? hhead'
      have hxk : x < k := hsort.2.2 x hxl k (by simp)
      obtain ⟨A, gs, h1, h2, h3⟩ := ihl ((k, r) :: fs) path (by simp) hsort.1 hhead'
      refine ⟨A, gs, ?_, ?_, ?_⟩
      · rw [search_left hxk]
        simpa [toPath] using h1
      · simpa [popMin] using h2
      · simp only [spineLen, List.length_cons] at h3 ⊢
        omega

/-- The right subtree of the root after accessing the leftmost node of `R`. -/
private def step {α : Type*} (R : BinaryTree α) : BinaryTree α := popMin R []

private theorem inorder_pairUp {α : Type*} :
    ∀ (acc : BinaryTree α) (fs : List (α × BinaryTree α)),
      inorder (pairUp acc fs) = inorder acc ++ fs.flatMap (fun p => p.1 :: inorder p.2)
  | _, [] => by simp [pairUp]
  | _, [(p, pr)] => by simp [pairUp]
  | acc, (p, pr) :: (g, gr) :: rest => by
      rw [pairUp, inorder_pairUp]
      simp

private theorem inorder_popMin {α : Type*} :
    ∀ (X : BinaryTree α) (fs : List (α × BinaryTree α)),
      inorder (popMin X fs) = (inorder X).tail ++ fs.flatMap (fun p => p.1 :: inorder p.2)
  | .nil, fs => by simp [popMin, inorder_pairUp]
  | .node _ .nil r, fs => by simp [popMin, inorder_pairUp]
  | .node k (.node k' l' r') r, fs => by
      rw [popMin, inorder_popMin, inorder_node _ (.node k' l' r') r,
        List.tail_append_of_ne_nil (by simp)]
      simp

private theorem inorder_step {α : Type*} (R : BinaryTree α) :
    inorder (step R) = (inorder R).tail := by
  simp [step, inorder_popMin]

private theorem splay_first (t : BinaryTree Nat) (m : Nat)
    (ht : inorder t = List.range' 1 (m + 1)) :
    bottomUpSplayWithRotations 1 t = (.node 1 .nil (step t), spineLen t - 1) := by
  have hne : t ≠ .nil := by
    rintro rfl
    simp [List.range'_succ] at ht
  have hsort : (inorder t).Pairwise (· < ·) := by
    rw [ht]
    exact List.pairwise_lt_range'
  have hhead : (inorder t).head? = some 1 := by
    rw [ht, List.head?_range']
    simp
  obtain ⟨A, gs, h1, h2, h3⟩ := search_spine 1 t [] [] hne hsort hhead
  rw [show toPath ([] : List (Nat × BinaryTree Nat)) ++ ([] : List (BottomUpFrame Nat)) = []
    from rfl, List.append_nil] at h1
  unfold bottomUpSplayWithRotations
  rw [h1]
  simp only [splayAux_toPath, step, h2]
  simp only [List.length_nil, Nat.add_zero] at h3
  rw [← h3]
  rfl

private theorem splay_next (i : Nat) (L R : BinaryTree Nat) (m : Nat)
    (hR : inorder R = List.range' (i + 1) (m + 1)) :
    bottomUpSplayWithRotations (i + 1) (.node i L R) =
      (.node (i + 1) (.node i L .nil) (step R), spineLen R) := by
  cases R with
  | nil => simp [List.range'_succ] at hR
  | node k' l' r' =>
    have hsort : (inorder (.node k' l' r')).Pairwise (· < ·) := by
      rw [hR]
      exact List.pairwise_lt_range'
    have hhead : (inorder (.node k' l' r')).head? = some (i + 1) := by
      rw [hR, List.head?_range']
      simp
    obtain ⟨A, gs, h1, h2, h3⟩ :=
      search_spine (i + 1) (.node k' l' r') [] [.right i L] (by simp) hsort hhead
    have h1' : bottomUpSearch (i + 1) (.node i L (.node k' l' r')) [] =
        (.node (i + 1) .nil A, toPath gs ++ [.right i L]) := by
      rw [search_right (Nat.lt_succ_self i)]
      exact h1
    unfold bottomUpSplayWithRotations
    rw [h1']
    simp only [splayAux_toPath_right, step, h2]
    simp only [List.length_nil, Nat.add_zero] at h3
    rw [h3]

private theorem inorder_iterate (t : BinaryTree Nat) (n : Nat)
    (ht : inorder t = List.range' 1 n) :
    ∀ i, inorder (step^[i] t) = List.range' (1 + i) (n - i)
  | 0 => by simpa using ht
  | i + 1 => by
      rw [Function.iterate_succ_apply', inorder_step, inorder_iterate t n ht i,
        List.tail_range']
      congr 1

private theorem run_eq (t : BinaryTree Nat) (n : Nat) (ht : inorder t = List.range' 1 n) :
    ∀ i, i + 1 ≤ n →
      ∃ L, bottomUpSplayRun (fun j => j + 1) t (i + 1) = .node (i + 1) L (step^[i + 1] t)
  | 0, hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine ⟨.nil, ?_⟩
      simp only [bottomUpSplayRun, bottomUpSplay, Nat.zero_add]
      rw [splay_first t m ht]
      rfl
  | i + 1, hn => by
      obtain ⟨L, hL⟩ := run_eq t n ht i (by omega)
      refine ⟨.node (i + 1) L .nil, ?_⟩
      have hR : inorder (step^[i + 1] t) = List.range' (i + 1 + 1) (n - (i + 2) + 1) := by
        rw [inorder_iterate t n ht (i + 1)]
        congr 1 <;> omega
      rw [bottomUpSplayRun, hL, bottomUpSplay, splay_next (i + 1) L _ _ hR,
        Function.iterate_succ_apply' step (i + 1)]

private theorem rotations_le (t : BinaryTree Nat) (n : Nat) (ht : inorder t = List.range' 1 n)
    (i : Nat) (hi : i < n) :
    bottomUpRotations (i + 1) (bottomUpSplayRun (fun j => j + 1) t i) ≤
      spineLen (step^[i] t) := by
  cases i with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [bottomUpSplayRun, bottomUpRotations, Function.iterate_zero, id, Nat.zero_add]
    rw [splay_first t m ht]
    exact Nat.sub_le _ _
  | succ i =>
    obtain ⟨L, hL⟩ := run_eq t n ht i (by omega)
    have hR : inorder (step^[i + 1] t) = List.range' (i + 1 + 1) (n - (i + 2) + 1) := by
      rw [inorder_iterate t n ht (i + 1)]
      congr 1 <;> omega
    rw [bottomUpRotations, hL, splay_next (i + 1) L _ _ hR]

/-- The length of the colored prefix of the right spine. -/
private def gv : BinaryTree Bool → Nat
  | .nil => 0
  | .node false _ _ => 0
  | .node true _ r => gv r + 1

/-- The extra potential of a colored node whose left child has `gv` value `h` and which has
`gv` value `g`; it pays for zig-zig steps where `g - h` is small. -/
private def bonus (h g : Nat) : Nat :=
  if h + 2 ≤ g then 0 else if h + 1 ≤ g then 4 else 8

/-- The potential of a colored node off the right spine. -/
private def phi (h g : Nat) : Nat := h * h + bonus h g

/-- The potential of a subtree hanging off the right spine. -/
private def pot : BinaryTree Bool → Nat
  | .nil => 0
  | .node false l r => 18 + pot l + pot r
  | .node true l r => phi (gv l) (gv r + 1) + pot l + pot r

/-- The potential of a right subtree of the root: right-spine nodes have potential `0`. -/
private def topPot : BinaryTree Bool → Nat
  | .nil => 0
  | .node _ l r => pot l + topPot r

/-- Colors the left spine. -/
private def markSpine : BinaryTree Bool → BinaryTree Bool
  | .nil => .nil
  | .node _ l r => .node true (markSpine l) r

/-- No node is colored. -/
private def AllFalse : BinaryTree Bool → Prop
  | .nil => True
  | .node c l r => c = false ∧ AllFalse l ∧ AllFalse r

/-- Uncolored nodes have uncolored subtrees, and a colored node has at least the `gv` value
of its left child. -/
private def Good : BinaryTree Bool → Prop
  | .nil => True
  | .node false l r => AllFalse l ∧ AllFalse r
  | .node true l r => Good l ∧ Good r ∧ gv l ≤ gv r + 1

private theorem good_of_allFalse : ∀ {X : BinaryTree Bool}, AllFalse X → Good X
  | .nil, _ => trivial
  | .node c l r, ⟨hc, hl, hr⟩ => by
      subst hc
      exact ⟨hl, hr⟩

private theorem gv_of_allFalse : ∀ {X : BinaryTree Bool}, AllFalse X → gv X = 0
  | .nil, _ => rfl
  | .node c _ _, ⟨hc, _, _⟩ => by
      subst hc
      rfl

private theorem gv_markSpine : ∀ {X : BinaryTree Bool}, Good X →
    gv (markSpine X) ≤ max (gv X) 1
  | .nil, _ => by simp [markSpine, gv]
  | .node false _ r, ⟨_, hr⟩ => by simp [markSpine, gv, gv_of_allFalse hr]
  | .node true _ _, _ => by simp [markSpine, gv]

private theorem good_markSpine : ∀ {X : BinaryTree Bool}, Good X → Good (markSpine X)
  | .nil, _ => trivial
  | .node false l r, ⟨hl, hr⟩ => by
      have hgl := gv_markSpine (good_of_allFalse hl)
      refine ⟨good_markSpine (good_of_allFalse hl), good_of_allFalse hr, ?_⟩
      rw [gv_of_allFalse hl] at hgl
      rw [gv_of_allFalse hr]
      omega
  | .node true l r, ⟨hl, hr, hlr⟩ => by
      have hgl := gv_markSpine hl
      refine ⟨good_markSpine hl, hr, ?_⟩
      omega

private theorem phi_le_nine {h : Nat} (hh : h ≤ 1) (g : Nat) : phi h g ≤ 9 := by
  unfold phi bonus
  have : h * h ≤ 1 * 1 := Nat.mul_le_mul hh hh
  split_ifs <;> omega

private theorem pot_markSpine_allFalse : ∀ {X : BinaryTree Bool}, AllFalse X → X ≠ .nil →
    pot (markSpine X) + 9 ≤ pot X
  | .nil, _, h => absurd rfl h
  | .node c l r, ⟨hc, hl, hr⟩, _ => by
      subst hc
      have hg : gv (markSpine l) ≤ 1 := by
        have := gv_markSpine (good_of_allFalse hl)
        rw [gv_of_allFalse hl] at this
        omega
      have hphi := phi_le_nine hg (gv r + 1)
      simp only [markSpine, pot]
      cases l with
      | nil =>
        simp only [markSpine, pot, gv] at hphi ⊢
        omega
      | node c' l' r' =>
        have ih := pot_markSpine_allFalse hl (by simp)
        omega

private theorem pot_markSpine : ∀ {X : BinaryTree Bool}, Good X → pot (markSpine X) ≤ pot X
  | .nil, _ => le_rfl
  | .node false l r, ⟨hl, hr⟩ => by
      have hg : gv (markSpine l) ≤ 1 := by
        have := gv_markSpine (good_of_allFalse hl)
        rw [gv_of_allFalse hl] at this
        omega
      have hphi := phi_le_nine hg (gv r + 1)
      have ih := pot_markSpine (good_of_allFalse hl)
      simp only [markSpine, pot]
      omega
  | .node true l r, ⟨hl, _, _⟩ => by
      have ih := pot_markSpine hl
      simp only [markSpine, pot]
      cases l with
      | nil => simp [markSpine, pot]
      | node c' l' r' =>
        cases c' with
        | true =>
          simp only [markSpine, gv] at ih ⊢
          omega
        | false =>
          rcases hl with ⟨hl1, hl2⟩
          have hm := pot_markSpine_allFalse (X := .node false l' r') ⟨rfl, hl1, hl2⟩ (by simp)
          have hphi := phi_le_nine (le_refl 1) (gv r + 1)
          simp only [markSpine, gv, gv_of_allFalse hl2, Nat.zero_add] at hm hphi ⊢
          omega

private theorem mid_arith {a b c : Nat} (hab : a ≤ b + 1) (hbc : b ≤ c) :
    phi (a + 1) (c + 2) + phi b (c + 1) + 2 ≤ phi a (b + 1) + phi (b + 1) (c + 1) := by
  unfold phi bonus
  have e1 : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have e2 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  rw [e1, e2]
  split_ifs <;> omega

private theorem bot_arith {a' a b c : Nat} (ha : a' ≤ a) (hab : a ≤ b + 1) (hbc : b ≤ c) :
    phi a' (c + 2) + phi b (c + 1) ≤ phi a (b + 1) + phi (b + 1) (c + 1) := by
  unfold phi bonus
  have e2 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have e3 : a' * a' ≤ a * a := Nat.mul_le_mul ha ha
  rw [e2]
  split_ifs <;> omega

private theorem add_one_add_one (x : Nat) : x + 1 + 1 = x + 2 := rfl

/-- Reassembles a tree from a subtree and the left-spine frames above it, nearest first. -/
private def rebuild {α : Type*} : BinaryTree α → List (α × BinaryTree α) → BinaryTree α
  | x, [] => x
  | x, (k, r) :: fs => rebuild (.node k x r) fs

/-- The left spine is colored. -/
private def LeftColored : BinaryTree Bool → Prop
  | .nil => True
  | .node c l _ => c = true ∧ LeftColored l

/-- The left subtrees of the right-spine nodes satisfy `Good`. -/
private def TopGood : BinaryTree Bool → Prop
  | .nil => True
  | .node _ l r => Good l ∧ TopGood r

/-- The invariant of the colored right subtree of the root: its root and left spine are
colored, and the subtrees hanging off its right spine satisfy `Good`. -/
private def TopInv : BinaryTree Bool → Prop
  | .nil => True
  | .node c l r => c = true ∧ LeftColored l ∧ Good l ∧ TopGood r

/-- The invariant of left-spine frames above a node whose `gv` value is `h`. -/
private def FramesOK : Nat → List (Bool × BinaryTree Bool) → Prop
  | _, [] => True
  | _, [(c, b)] => c = true ∧ TopGood b
  | h, (c, b) :: f :: fs => c = true ∧ Good b ∧ h ≤ gv b + 1 ∧ FramesOK (gv b + 1) (f :: fs)

/-- The potential carried by colored left-spine frames above a node whose `gv` value is `h`; the
frames' own colors are not read. -/
private def qOld : Nat → List (Bool × BinaryTree Bool) → Nat
  | _, [] => 0
  | _, [(_, b)] => topPot b
  | h, (_, b) :: f :: fs => phi h (gv b + 1) + pot b + qOld (gv b + 1) (f :: fs)

/-- The potential carried by colored frames after `pairUp`, above a node whose `gv` value is `h`;
the frames' own colors are not read. -/
private def qNew : Nat → List (Bool × BinaryTree Bool) → Nat
  | _, [] => 0
  | _, [(_, b)] => topPot b
  | _, [(_, b1), (_, b2)] => pot b1 + topPot b2
  | h, (_, b1) :: (_, b2) :: f :: fs =>
      phi h (gv b2 + 2) + phi (gv b1) (gv b2 + 1) + pot b1 + pot b2 + qNew (gv b2 + 2) (f :: fs)

private theorem leftColored_markSpine : ∀ X : BinaryTree Bool, LeftColored (markSpine X)
  | .nil => trivial
  | .node _ l _ => ⟨rfl, leftColored_markSpine l⟩

private theorem framesOK_colors : ∀ (h : Nat) (fs : List (Bool × BinaryTree Bool)),
    FramesOK h fs → ∀ p ∈ fs, p.1 = true
  | _, [], _ => by simp
  | _, [(c, b)], hok => by
      obtain ⟨hc, _⟩ := hok
      simpa using hc
  | _, (c, b) :: f :: fs, hok => by
      obtain ⟨hc, _, _, hrest⟩ := hok
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hc
      · exact framesOK_colors _ (f :: fs) hrest p hp

private theorem topPot_rebuild : ∀ (X : BinaryTree Bool) (fs : List (Bool × BinaryTree Bool)),
    (∀ p ∈ fs, p.1 = true) → fs ≠ [] → topPot (rebuild X fs) = pot X + qOld (gv X) fs
  | _, [], _, h => absurd rfl h
  | X, [(c, b)], _, _ => by simp [rebuild, topPot, qOld]
  | X, (c, b) :: f :: fs, hc, _ => by
      have hc1 : c = true := hc (c, b) (by simp)
      subst hc1
      rw [rebuild, topPot_rebuild (.node true X b) (f :: fs)
        (fun p hp => hc p (List.mem_cons_of_mem _ hp)) (by simp)]
      simp only [pot, gv, qOld]
      omega

private theorem topPot_pairUp : ∀ (X : BinaryTree Bool) (fs : List (Bool × BinaryTree Bool)),
    (∀ p ∈ fs, p.1 = true) → fs ≠ [] → topPot (pairUp X fs) = pot X + qNew (gv X) fs
  | _, [], _, h => absurd rfl h
  | X, [(c, b)], _, _ => by simp [pairUp, topPot, qNew]
  | X, [(c1, b1), (c2, b2)], _, _ => by simp [pairUp, topPot, qNew]
  | X, (c1, b1) :: (c2, b2) :: f :: fs, hc, _ => by
      have h1 : c1 = true := hc (c1, b1) (by simp)
      have h2 : c2 = true := hc (c2, b2) (by simp)
      subst h1
      subst h2
      rw [pairUp, topPot_pairUp _ (f :: fs)
        (fun p hp => hc p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))) (by simp)]
      simp only [pot, gv, qNew, add_one_add_one]
      omega

private theorem mid_lemma : ∀ (h : Nat) (fs : List (Bool × BinaryTree Bool)),
    FramesOK h fs → fs ≠ [] → qNew (h + 1) fs + 2 * ((fs.length - 1) / 2) ≤ qOld h fs
  | _, [], _, hne => absurd rfl hne
  | h, [(c, b)], _, _ => by simp [qNew, qOld]
  | h, [(c1, b1), (c2, b2)], _, _ => by simp [qNew, qOld]
  | h, (c1, b1) :: (c2, b2) :: f :: fs, hok, _ => by
      obtain ⟨_, _, hh, _, _, hb, hrest⟩ := hok
      have ih := mid_lemma (gv b2 + 1) (f :: fs) hrest (by simp)
      have harith := mid_arith (a := h) (b := gv b1) (c := gv b2) hh (by omega)
      simp only [qNew, qOld, List.length_cons, add_one_add_one] at ih ⊢
      omega

private theorem frames_step (a' a : Nat) : ∀ (fs : List (Bool × BinaryTree Bool)),
    a' ≤ a → FramesOK a fs → fs ≠ [] → fs.length + 1 + qNew a' fs ≤ qOld a fs + 5
  | [], _, _, hne => absurd rfl hne
  | [(c, b)], _, _, _ => by
      simp only [qNew, qOld, List.length_singleton]
      omega
  | [(c1, b1), (c2, b2)], _, _, _ => by
      simp [qNew, qOld]
      omega
  | (c1, b1) :: (c2, b2) :: f :: fs, ha, hok, _ => by
      obtain ⟨_, _, hh, _, _, hb, hrest⟩ := hok
      have hmid := mid_lemma (gv b2 + 1) (f :: fs) hrest (by simp)
      have harith := bot_arith (a' := a') (a := a) (b := gv b1) (c := gv b2) ha hh (by omega)
      simp only [qNew, qOld, List.length_cons, add_one_add_one] at hmid ⊢
      omega

private theorem frames_of_topInv : ∀ (X : BinaryTree Bool) (fs : List (Bool × BinaryTree Bool)),
    TopInv (rebuild X fs) → fs ≠ [] → LeftColored X ∧ Good X ∧ FramesOK (gv X) fs
  | _, [], _, hne => absurd rfl hne
  | X, [(c, b)], hinv, _ => by
      simp only [rebuild, TopInv] at hinv
      obtain ⟨hc, hl, hg, ht⟩ := hinv
      exact ⟨hl, hg, hc, ht⟩
  | X, (c, b) :: f :: fs, hinv, _ => by
      rw [rebuild] at hinv
      obtain ⟨⟨hc, hl⟩, hg, hok⟩ := frames_of_topInv (.node c X b) (f :: fs) hinv (by simp)
      subst hc
      obtain ⟨hgX, hgb, hle⟩ := hg
      exact ⟨hl, hgX, rfl, hgb, hle, hok⟩

private theorem topInv_pairUp : ∀ (h : Nat) (fs : List (Bool × BinaryTree Bool))
    (acc : BinaryTree Bool), Good acc → LeftColored acc → gv acc ≤ h + 1 → FramesOK h fs →
    fs ≠ [] → TopInv (pairUp acc fs)
  | _, [], _, _, _, _, _, hne => absurd rfl hne
  | _, [(c, b)], acc, hg, hl, _, hok, _ => by
      obtain ⟨hc, ht⟩ := hok
      simp only [pairUp, TopInv]
      exact ⟨hc, hl, hg, ht⟩
  | _, [(c1, b1), (c2, b2)], acc, hg, hl, _, hok, _ => by
      obtain ⟨hc1, hb1, _, _, ht⟩ := hok
      simp only [pairUp, TopInv, TopGood]
      exact ⟨hc1, hl, hg, hb1, ht⟩
  | h, (c1, b1) :: (c2, b2) :: f :: fs, acc, hg, hl, hacc, hok, _ => by
      obtain ⟨hc1, hb1, hh1, hc2, hb2, hh2, hrest⟩ := hok
      subst hc1
      subst hc2
      rw [pairUp]
      refine topInv_pairUp (gv b2 + 1) (f :: fs) _ ⟨hg, ⟨hb1, hb2, by omega⟩, ?_⟩ ⟨rfl, hl⟩
        ?_ hrest (by simp)
      · simp only [gv]
        omega
      · simp only [gv]
        omega

/-- `popMin` on colored trees: the left spine of the right subtree of the removed node is
colored. -/
private def popMinC : BinaryTree Bool → List (Bool × BinaryTree Bool) → BinaryTree Bool
  | .nil, fs => pairUp .nil fs
  | .node _ .nil r, fs => pairUp (markSpine r) fs
  | .node k (.node k' l' r') r, fs => popMinC (.node k' l' r') ((k, r) :: fs)

private theorem descent : ∀ (X : BinaryTree Bool) (fs : List (Bool × BinaryTree Bool)),
    X ≠ .nil → ∃ c A gs, popMinC X fs = pairUp (markSpine A) gs ∧
      rebuild X fs = rebuild (.node c .nil A) gs ∧ gs.length + 1 = spineLen X + fs.length
  | .nil, _, h => absurd rfl h
  | .node c .nil r, fs, _ => ⟨c, r, fs, by simp [popMinC], rfl, by simp [spineLen, Nat.add_comm]⟩
  | .node k (.node k' l' r') r, fs, _ => by
      obtain ⟨c, A, gs, h1, h2, h3⟩ := descent (.node k' l' r') ((k, r) :: fs) (by simp)
      refine ⟨c, A, gs, ?_, ?_, ?_⟩
      · rw [popMinC]
        exact h1
      · rw [← h2]
        rfl
      · simp only [spineLen, List.length_cons] at h3 ⊢
        omega

private theorem bottom_step (c : Bool) (A : BinaryTree Bool) (fs : List (Bool × BinaryTree Bool))
    (hinv : TopInv (rebuild (.node c .nil A) fs)) :
    fs.length + 1 + topPot (pairUp (markSpine A) fs) ≤ topPot (rebuild (.node c .nil A) fs) + 5 ∧
      TopInv (pairUp (markSpine A) fs) := by
  rcases fs with _ | ⟨f, fs⟩
  · simp only [rebuild, pairUp, TopInv] at hinv ⊢
    obtain ⟨_, _, _, hA⟩ := hinv
    cases A with
    | nil => simp [markSpine, topPot]
    | node d l r =>
      obtain ⟨hl, hr⟩ := hA
      have := pot_markSpine hl
      refine ⟨?_, rfl, leftColored_markSpine l, good_markSpine hl, hr⟩
      simp only [markSpine, topPot, pot, List.length_nil]
      omega
  · obtain ⟨hlc, hgood, hok⟩ := frames_of_topInv _ _ hinv (by simp)
    obtain ⟨hc, -⟩ := hlc
    subst hc
    obtain ⟨-, hA, -⟩ := hgood
    have hcol := framesOK_colors _ _ hok
    have hgA := gv_markSpine hA
    have hpA := pot_markSpine hA
    have hfs := frames_step (gv (markSpine A)) (gv A + 1) (f :: fs) (by omega) hok (by simp)
    refine ⟨?_, topInv_pairUp (gv A + 1) (f :: fs) _ (good_markSpine hA)
      (leftColored_markSpine A) (by omega) hok (by simp)⟩
    rw [topPot_rebuild _ _ hcol (by simp), topPot_pairUp _ _ hcol (by simp)]
    simp only [pot, gv] at hfs ⊢
    omega

/-- `step` on colored trees. -/
private def cstep (R : BinaryTree Bool) : BinaryTree Bool := popMinC R []

private theorem cstep_le (R : BinaryTree Bool) (hR : TopInv R) :
    spineLen R + topPot (cstep R) ≤ topPot R + 5 ∧ TopInv (cstep R) := by
  cases R with
  | nil => simp [cstep, popMinC, pairUp, spineLen, topPot, TopInv]
  | node c l r =>
    obtain ⟨c', A, gs, h1, h2, h3⟩ := descent (.node c l r) [] (by simp)
    have h2' : BinaryTree.node c l r = rebuild (.node c' .nil A) gs := h2
    have hb := bottom_step c' A gs (h2' ▸ hR)
    simp only [List.length_nil, Nat.add_zero] at h3
    rw [cstep, h1, ← h3, h2']
    exact ⟨hb.1, hb.2⟩

private theorem sum_bound : ∀ (N : Nat) (X : BinaryTree Bool), TopInv X →
    (∑ i ∈ Finset.range N, spineLen (cstep^[i] X)) + topPot (cstep^[N] X) ≤ topPot X + 5 * N
  | 0, X, _ => by simp
  | N + 1, X, hX => by
      obtain ⟨h1, h2⟩ := cstep_le X hX
      have ih := sum_bound N (cstep X) h2
      rw [Finset.sum_range_succ']
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id] at ih ⊢
      omega

private theorem map_pairUp {α β : Type*} (f : α → β) :
    ∀ (acc : BinaryTree α) (fs : List (α × BinaryTree α)),
      (pairUp acc fs).map f = pairUp (acc.map f) (fs.map fun p => (f p.1, p.2.map f))
  | _, [] => by simp [pairUp]
  | _, [(p, pr)] => by simp [pairUp, BinaryTree.map]
  | acc, (p, pr) :: (g, gr) :: rest => by
      rw [pairUp, map_pairUp f _ rest]
      simp [pairUp, BinaryTree.map]

private theorem map_popMin {α β : Type*} (f : α → β) :
    ∀ (X : BinaryTree α) (fs : List (α × BinaryTree α)),
      (popMin X fs).map f = popMin (X.map f) (fs.map fun p => (f p.1, p.2.map f))
  | .nil, fs => by simp [popMin, map_pairUp, BinaryTree.map]
  | .node _ .nil r, fs => by simp [popMin, map_pairUp, BinaryTree.map]
  | .node k (.node k' l' r') r, fs => by
      rw [popMin, map_popMin f _ ((k, r) :: fs)]
      simp [popMin, BinaryTree.map]

private theorem map_markSpine (X : BinaryTree Bool) :
    (markSpine X).map (fun _ => ()) = X.map (fun _ => ()) := by
  induction X with
  | nil => rfl
  | node c l r ihl _ => simp [markSpine, BinaryTree.map, ihl]

private theorem map_popMinC :
    ∀ (X : BinaryTree Bool) (fs : List (Bool × BinaryTree Bool)),
      (popMinC X fs).map (fun _ => ()) =
        popMin (X.map (fun _ => ())) (fs.map fun p => ((), p.2.map (fun _ => ())))
  | .nil, fs => by simp [popMinC, popMin, map_pairUp, BinaryTree.map]
  | .node _ .nil r, fs => by
      simp [popMinC, popMin, map_pairUp, BinaryTree.map, map_markSpine]
  | .node k (.node k' l' r') r, fs => by
      rw [popMinC, map_popMinC _ ((k, r) :: fs)]
      simp [popMin, BinaryTree.map]

private theorem spineLen_map {α β : Type*} (f : α → β) (X : BinaryTree α) :
    spineLen (X.map f) = spineLen X := by
  induction X with
  | nil => rfl
  | node _ l _ ihl _ => simp [BinaryTree.map, spineLen, ihl]

private theorem shape_step_iter {α : Type*} (t : BinaryTree α) : ∀ i,
    (step^[i] t).map (fun _ => ()) = step^[i] (t.map (fun _ => ()))
  | 0 => rfl
  | i + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, step, map_popMin,
        shape_step_iter t i]
      rfl

private theorem shape_cstep_iter (X : BinaryTree Bool) : ∀ i,
    (cstep^[i] X).map (fun _ => ()) = step^[i] (X.map (fun _ => ()))
  | 0 => rfl
  | i + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', cstep, step, map_popMinC,
        shape_cstep_iter X i]
      rfl

/-- Colors the left spine only. -/
private def leftTrue {α : Type*} : BinaryTree α → BinaryTree Bool
  | .nil => .nil
  | .node _ l r => .node true (leftTrue l) (r.map fun _ => false)

/-- Colors the right spine only. -/
private def rightTrue {α : Type*} : BinaryTree α → BinaryTree Bool
  | .nil => .nil
  | .node _ l r => .node true (l.map fun _ => false) (rightTrue r)

/-- The initial coloring: the left and right spines are colored. -/
private def color0 {α : Type*} : BinaryTree α → BinaryTree Bool
  | .nil => .nil
  | .node _ l r => .node true (leftTrue l) (rightTrue r)

private theorem allFalse_map {α : Type*} (X : BinaryTree α) :
    AllFalse (X.map fun _ => false) := by
  induction X with
  | nil => trivial
  | node _ l r ihl ihr => exact ⟨rfl, ihl, ihr⟩

private theorem numNodes_map {α β : Type*} (f : α → β) (X : BinaryTree α) :
    (X.map f).numNodes = X.numNodes := by
  induction X with
  | nil => rfl
  | node _ l r ihl ihr => simp [BinaryTree.map, ihl, ihr]

private theorem shape_map {α β : Type*} (f : α → β) (X : BinaryTree α) :
    (X.map f).map (fun _ => ()) = X.map (fun _ => ()) := by
  induction X with
  | nil => rfl
  | node _ l r ihl ihr => simp [BinaryTree.map, ihl, ihr]

private theorem pot_allFalse : ∀ {X : BinaryTree Bool}, AllFalse X → pot X = 18 * X.numNodes
  | .nil, _ => rfl
  | .node c l r, ⟨hc, hl, hr⟩ => by
      subst hc
      simp only [pot, BinaryTree.numNodes, pot_allFalse hl, pot_allFalse hr]
      omega

private theorem leftTrue_props {α : Type*} : ∀ X : BinaryTree α,
    Good (leftTrue X) ∧ LeftColored (leftTrue X) ∧ gv (leftTrue X) ≤ 1 ∧
      pot (leftTrue X) ≤ 18 * X.numNodes
  | .nil => by simp [leftTrue, Good, LeftColored, gv, pot]
  | .node _ l r => by
      obtain ⟨h1, h2, h3, h4⟩ := leftTrue_props l
      have hA := allFalse_map r
      have hphi := phi_le_nine h3 (gv (r.map fun _ => false) + 1)
      refine ⟨⟨h1, good_of_allFalse hA, ?_⟩, ⟨rfl, h2⟩, ?_, ?_⟩
      · rw [gv_of_allFalse hA]
        omega
      · simp [leftTrue, gv, gv_of_allFalse hA]
      · simp only [leftTrue, pot, pot_allFalse hA, numNodes_map, BinaryTree.numNodes] at hphi ⊢
        omega

private theorem rightTrue_props {α : Type*} : ∀ X : BinaryTree α,
    TopGood (rightTrue X) ∧ topPot (rightTrue X) ≤ 18 * X.numNodes
  | .nil => by simp [rightTrue, TopGood, topPot]
  | .node _ l r => by
      obtain ⟨h1, h2⟩ := rightTrue_props r
      have hA := allFalse_map l
      refine ⟨⟨good_of_allFalse hA, h1⟩, ?_⟩
      simp only [rightTrue, topPot, pot_allFalse hA, numNodes_map, BinaryTree.numNodes]
      omega

private theorem color0_props {α : Type*} (X : BinaryTree α) :
    TopInv (color0 X) ∧ topPot (color0 X) ≤ 18 * X.numNodes := by
  cases X with
  | nil => simp [color0, TopInv, topPot]
  | node _ l r =>
    obtain ⟨h1, h2, _, h4⟩ := leftTrue_props l
    obtain ⟨h5, h6⟩ := rightTrue_props r
    refine ⟨⟨rfl, h2, h1, h5⟩, ?_⟩
    simp only [color0, topPot, BinaryTree.numNodes]
    omega

private theorem shape_leftTrue {α : Type*} (X : BinaryTree α) :
    (leftTrue X).map (fun _ => ()) = X.map (fun _ => ()) := by
  induction X with
  | nil => rfl
  | node _ l r ihl _ => simp [leftTrue, BinaryTree.map, ihl, shape_map]

private theorem shape_rightTrue {α : Type*} (X : BinaryTree α) :
    (rightTrue X).map (fun _ => ()) = X.map (fun _ => ()) := by
  induction X with
  | nil => rfl
  | node _ l r _ ihr => simp [rightTrue, BinaryTree.map, ihr, shape_map]

private theorem shape_color0 {α : Type*} (X : BinaryTree α) :
    (color0 X).map (fun _ => ()) = X.map (fun _ => ()) := by
  cases X with
  | nil => rfl
  | node _ l r => simp [color0, BinaryTree.map, shape_leftTrue, shape_rightTrue]

/-- **Sequential access in splay trees takes at most 23n rotations.** For every natural number
`n` and every binary tree `t` with natural-number keys whose inorder traversal is `1, …, n`,
accessing the keys `1, …, n` in increasing order by standard Sleator-Tarjan bottom-up splaying,
each access applied to the tree the previous ones produced, performs at most `23 * n` single
rotations in total. Zig-zig and zig-zag steps are paired from the accessed node upward, with a
final zig only at the root; a zig-zig or zig-zag step counts two single rotations, and a zig
one. The empty tree is included.

Source: derived here, with the constant `23` and with no hypothesis on `t` other than its
inorder traversal, for the sequential access theorem of
[R. E. Tarjan, *Sequential access in splay trees takes linear time*][tarjan1985sequential], as
restated in [N. Kakimura and Y. Terai, *A Refined Analysis of the Sequential Access Theorem for
Splay Trees* (§1, p. 1)][kakimura2026refined], the version read. -/
public theorem sequential_access_rotations_le (n : Nat) (t : BinaryTree Nat)
    (hKeys : BinarySearchTree.inorder t = List.range' 1 n) :
    (∑ i ∈ Finset.range n,
      bottomUpRotations (i + 1) (bottomUpSplayRun (fun j => j + 1) t i)) ≤ 23 * n := by
  obtain ⟨hinv, hpot⟩ := color0_props t
  have hsize : t.numNodes = n := by
    rw [BinarySearchTree.numNodes_eq_length_inorder, hKeys, List.length_range']
  have hsum := sum_bound n (color0 t) hinv
  calc (∑ i ∈ Finset.range n,
        bottomUpRotations (i + 1) (bottomUpSplayRun (fun j => j + 1) t i))
      ≤ ∑ i ∈ Finset.range n, spineLen (step^[i] t) :=
        Finset.sum_le_sum fun i hi => rotations_le t n hKeys i (Finset.mem_range.mp hi)
    _ = ∑ i ∈ Finset.range n, spineLen (cstep^[i] (color0 t)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← spineLen_map (fun _ => ()) (step^[i] t),
          ← spineLen_map (fun _ => ()) (cstep^[i] (color0 t)), shape_step_iter,
          shape_cstep_iter, shape_color0]
    _ ≤ 23 * n := by omega

-- The statement names `hOrdered` and `hKeys` but never mentions them again; the proof drops
-- `hOrdered` (see `sequential_access_rotations_le`).
set_option linter.unusedVariables false in
/-- **Sequential access in splay trees takes linear time.** There is a uniform constant `C`
such that, from any ordered binary search tree with exactly the distinct keys `1, …, n`,
accessing those keys in increasing order by standard Sleator-Tarjan bottom-up splaying
performs at most `C * n` single rotations in total. Zig-zig and zig-zag steps are paired from
the accessed node upward, with a final zig only at the root. The empty tree is included.

Source: Robert E. Tarjan, "Sequential Access in Splay Trees Takes Linear Time",
Combinatorica 5(4) (1985). -/
public theorem sequential_access_linear :
    ∃ C : Nat, ∀ (n : Nat) (t : BinaryTree Nat)
      (hOrdered : BinarySearchTree.Ordered t)
      (hKeys : BinarySearchTree.inorder t = List.range' 1 n),
      (∑ i ∈ Finset.range n,
        bottomUpRotations (i + 1) (bottomUpSplayRun (fun j => j + 1) t i)) ≤ C * n :=
  ⟨23, fun n t _ hKeys => sequential_access_rotations_le n t hKeys⟩

end Cslib.Algorithms.Lean.SplayTree
