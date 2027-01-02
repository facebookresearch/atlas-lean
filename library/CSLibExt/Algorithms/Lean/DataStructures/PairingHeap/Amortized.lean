/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Amortized_Complexity/Pairing_Heap_List2_Analysis.thy` (Archive of Formal Proofs, entry `Amortized Complexity`, https://isa-afp.org/entries/Amortized_Complexity.html):
Copyright (c) 2016 Tobias Nipkow. All rights reserved.
Licensed under the BSD License.
Authors: Tobias Nipkow (based on Hauke Brinkop's tree proofs)

`thys/Amortized_Complexity/Pairing_Heap_Tree_Analysis2.thy` (Archive of Formal Proofs, entry `Amortized Complexity`, https://isa-afp.org/entries/Amortized_Complexity.html):
Copyright (c) 2020 Hauke Brinkop and Tobias Nipkow. All rights reserved.
Licensed under the BSD License.
Authors: Hauke Brinkop and Tobias Nipkow

`thys/Amortized_Complexity/Priority_Queue_ops_merge.thy` (Archive of Formal Proofs, entry `Amortized Complexity`, https://isa-afp.org/entries/Amortized_Complexity.html):
Copyright (c) 2014 Tobias Nipkow. All rights reserved.
Licensed under the BSD License.
Authors: Tobias Nipkow
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.PairingHeap.List2
public import CSLibExt.Algorithms.Lean.DataStructures.PairingHeap.Tree
public import CSLibExt.Algorithms.Lean.DataStructures.Amortized.Framework
public import MathlibExt.Analysis.SpecialFunctions.Log.LogbInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.List.Induction
import Mathlib.Tactic.ByCases
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Coe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairing heaps: amortized analysis

Potential-method analyses of two pairing-heap representations. The
`Tree` representation uses Mathlib `BinaryTree α`, with nodes
`BinaryTree.node x l r`, the potential `Tree.phiTree`, and the
right-spine length `Tree.len`. The `List2` representation uses
`Heap α = Option (Hp α)`, with `szHp`, `szList`, and `szHeap` for size
and `phiHp`, `phiList`, and `phiHeap` for potential. For each
representation, this module gives potential-change bounds, the
bounds `A_insert`, `A_merge`, and `A_delMin`
for an assigned time plus a potential change, an `AmortizedData` value
over the shared operation type `Op`, and the resulting bound on
well-formed operation histories. It also gives `List2.trees` and
`List2.treeHp`, with equations relating `BinaryTree.numNodes` and
`Tree.phiTree` to the `List2` size and potential functions. The `Tree`
section comes first because those equations refer to `Tree.phiTree`.
No `List1` amortized analysis is included.

Operation histories use the shared `Amortized.Framework`
(`AmortizedData`, `RoseTree`, `wf`, `cost_sum`, `U_sum`, and
`t_sum_le_U_sum`). The logarithm inequalities are
`Real.ld_sum_inequality` and `Real.ld_le_2ld` from
`MathlibExt.Analysis.SpecialFunctions.Log.LogbInequalities`.

The cost model counts only the stated time functions:
`Tree.Tinsert`, `Tree.Tmerge`, and `Tree.TdelMin` from this module,
and `List2.Tinsert`, `List2.Tmerge`, and `List2.TdelMin` from
`PairingHeap.List2`. `Tree.Tlink`, `Tree.Tpass1`, and `Tree.Tpass2`
are also defined in this module; the two pass functions occur in
`Tree.TdelMin`. Insert and merge are assigned `0` in both
representations. The `A_*` bounds and the history cost sums are about
these assigned values, not total runtime. The history theorems assume
`wf`; the execution, cost, and bound functions are total, and their
docstrings state the fallback values for argument lists that do not
have a specified shape. No heap-order (`pheap`) hypothesis is assumed
in this module. `Tree.isRoot` hypotheses appear only where stated; the
`Tree` instance invariant is `isRoot`, and the `List2` instance
invariant is `fun _ => True`.

References: T. Nipkow (ed.), *Functional Data Structures and
Algorithms: A Proof Assistant Approach*, ACM Books, 2025, Chapter 23,
§§23.2–23.3; Archive of Formal Proofs entry `Amortized Complexity`
(BSD, https://isa-afp.org/entries/Amortized_Complexity.html),
`thys/Amortized_Complexity/Pairing_Heap_List2_Analysis.thy`
(Tobias Nipkow, 2016, based on Hauke Brinkop's tree proofs),
`thys/Amortized_Complexity/Pairing_Heap_Tree_Analysis2.thy`
(Hauke Brinkop and Tobias Nipkow, 2020), and
`thys/Amortized_Complexity/Priority_Queue_ops_merge.thy`
(Tobias Nipkow, 2014).
-/

@[expose] public section

set_option autoImplicit false

universe u v

namespace Cslib.Algorithms.Lean
namespace PairingHeap

open Cslib.Algorithms.Lean.Amortized
open BinaryTree

variable {α : Type u}

/-- The four pairing-heap operations over an element type `β`:
`Empty`, `Insert x` for `x : β`, `DelMin`, and `Merge`. Only `Insert`
carries data; argument states are not stored in an `Op`.
(`Priority_Queue_ops_merge.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `op`.) -/
inductive Op (β : Type u) where
  | Empty : Op β
  | Insert : β → Op β
  | DelMin : Op β
  | Merge : Op β

/-- The number of argument states of an operation, defined by
`arityOp .Empty = 0`, `arityOp (.Insert x) = 1` for every `x`,
`arityOp .DelMin = 1`, and `arityOp .Merge = 2`.
(`Priority_Queue_ops_merge.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `arity`.) -/
def arityOp : Op α → ℕ
  | .Empty => 0
  | .Insert _ => 1
  | .DelMin => 1
  | .Merge => 2

namespace Tree

/-- The real-valued potential on Mathlib `BinaryTree α`, defined by
`phiTree .nil = 0` and
`phiTree (.node x l r) =
Real.logb 2 ((numNodes (.node x l r) : ℝ)) + phiTree l + phiTree r`.
The node arguments are in Mathlib's order `x`, `l`, `r`, and the
logarithm argument is the cast of `numNodes` of the whole node.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*,
§23.3.) -/
noncomputable def phiTree : BinaryTree α → ℝ
  | .nil => 0
  | .node x l r => Real.logb 2 ((numNodes (BinaryTree.node x l r) : ℝ)) + phiTree l + phiTree r

theorem phiTree_leaf : phiTree (BinaryTree.nil : BinaryTree α) = 0 := by simp [phiTree]

theorem phiTree_node (l r : BinaryTree α) (x : α) :
    phiTree (BinaryTree.node x l r) =
      Real.logb 2 ((numNodes (BinaryTree.node x l r) : ℝ)) + phiTree l + phiTree r := by
  simp [phiTree]

private theorem logb_mono {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : Real.logb 2 a ≤ Real.logb 2 b :=
  Real.logb_le_logb_of_le (by norm_num) ha h

private theorem logb_nonneg {a : ℝ} (h : 1 ≤ a) : 0 ≤ Real.logb 2 a :=
  Real.logb_nonneg (by norm_num) h

theorem phiTree_nonneg (t : BinaryTree α) : 0 ≤ phiTree t := by
  induction t with
  | nil => rw [phiTree_leaf]
  | node x l r ihl ihr =>
    have := logb_nonneg (a := numNodes (BinaryTree.node x l r))
      (by rw [numNodes_node, Nat.cast_add_one]; exact le_add_of_nonneg_left (Nat.cast_nonneg _))
    rw [phiTree_node]
    linarith

/-! ### Potential, size, and right-spine length -/

/-- The right-spine length of a binary tree, defined by
`len .nil = 0` and `len (.node x l r) = 1 + len r` for every `x`, `l`,
and `r`. (`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs
entry `Amortized Complexity`, `len`.) -/
def len : BinaryTree α → ℕ
  | .nil => 0
  | .node _ _ r => 1 + len r

theorem len_leaf : len (BinaryTree.nil : BinaryTree α) = 0 := rfl

theorem len_node (l r : BinaryTree α) (x : α) :
    len (.node x l r) = 1 + len r := rfl

/-- With `[LinearOrder α]`, for every `hp : BinaryTree α`,
`numNodes (link hp) = numNodes hp`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `link_size`.) -/
theorem link_size [LinearOrder α] (hp : BinaryTree α) :
    numNodes (link hp) = numNodes hp := by
  match hp with
  | .nil | .node _ _ .nil => rfl
  | .node x l (.node y m r) =>
    rw [link]
    split <;> simp only [numNodes_node] <;> omega

-- Follow the pairs consumed by pass1, separating the two base cases.
private theorem spinePairInduction {P : BinaryTree α → Prop} (nil : P .nil)
    (single : ∀ x l, P (.node x l .nil))
    (pair : ∀ x l y m hs, P hs → P (.node x l (.node y m hs))) (t : BinaryTree α) : P t := by
  match t with
  | .nil => exact nil
  | .node x l .nil => exact single x l
  | .node x l (.node y m hs) => exact pair x l y m hs (spinePairInduction nil single pair hs)

/-- With `[LinearOrder α]`, for every `hs : BinaryTree α`,
`numNodes (pass1 hs) = numNodes hs`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `size_pass1`.) -/
theorem size_pass1 [LinearOrder α] (hs : BinaryTree α) :
    numNodes (pass1 hs) = numNodes hs := by
  induction hs using spinePairInduction with
  | nil | single => rfl
  | pair x l y m hs ih => simp only [pass1_cons2, link_size, numNodes_node, ih]

/-- With `[LinearOrder α]`, for every `hs : BinaryTree α`,
`numNodes (pass2 hs) = numNodes hs`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `size_pass2`.) -/
theorem size_pass2 [LinearOrder α] (hs : BinaryTree α) :
    numNodes (pass2 hs) = numNodes hs := by
  induction hs with
  | nil => rfl
  | node x l r _ ihr => simp only [pass2_cons, link_size, numNodes_node, ihr]

/-- With `[LinearOrder α]`, for `h1 h2 : BinaryTree α` satisfying
`isRoot h1` and `isRoot h2`,
`numNodes (merge h1 h2) = numNodes h1 + numNodes h2`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `size_merge`.) -/
theorem size_merge [LinearOrder α] {h1 h2 : BinaryTree α} (h1r : isRoot h1)
    (h2r : isRoot h2) :
    numNodes (merge h1 h2) = numNodes h1 + numNodes h2 := by
  rcases h1 with _ | ⟨x, l1, r1⟩ <;> rcases h2 with _ | ⟨y, l2, r2⟩
  · rfl
  · simp [merge_leaf_left]
  · simp [merge_leaf_right]
  · obtain rfl := (isRoot_node ..).mp h1r
    obtain rfl := (isRoot_node ..).mp h2r
    simp only [merge_node_node, link_size, numNodes_node, numNodes_leaf]
    omega

/-- With `[LinearOrder α]`, for every `hsx hsy hs : BinaryTree α` and
`x y : α`, with no hypothesis comparing `x` and `y`,
`phiTree (link (.node x hsx (.node y hsy hs))) =
phiTree hsx + phiTree hsy + phiTree hs +
Real.logb 2 (((numNodes hsx + numNodes hsy + 1 : ℕ) : ℝ)) +
Real.logb 2 ((numNodes (.node x hsx (.node y hsy hs)) : ℝ))`.
(Standalone form of an identity in the `ΔΦ_merge` proof in
`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`.) -/
theorem phiTree_link [LinearOrder α] (hsx hsy hs : BinaryTree α) (x y : α) :
    phiTree (link (.node x hsx (.node y hsy hs))) =
      phiTree hsx + phiTree hsy + phiTree hs
        + Real.logb 2 ((numNodes hsx + numNodes hsy + 1 : ℕ) : ℝ)
        + Real.logb 2 ((numNodes (.node x hsx (.node y hsy hs)) : ℕ) : ℝ) := by
  by_cases hc : x < y
  · simp only [link_eq_pos hc, phiTree_node, numNodes_node]
    push_cast
    ring_nf
  · simp only [link_eq_neg hc, phiTree_node, numNodes_node]
    push_cast
    ring_nf

/-- With `[LinearOrder α]`, for `x : α` and `hp : BinaryTree α`
satisfying `isRoot hp`,
`phiTree (insert x hp) - phiTree hp ≤
Real.logb 2 ((numNodes hp : ℝ) + 1)`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `ΔΦ_insert`.) -/
theorem deltaPhi_insert [LinearOrder α] {hp : BinaryTree α} (x : α)
    (hr : isRoot hp) :
    phiTree (insert x hp) - phiTree hp ≤ Real.logb 2 ((numNodes hp : ℝ) + 1) := by
  cases hp with
  | nil => simp [insert_eq, merge_leaf_right, phiTree_node, phiTree_leaf]
  | node y hs r =>
    obtain rfl := (isRoot_node ..).mp hr
    simp only [insert_eq, merge_node_node, phiTree_link, phiTree_node, phiTree_leaf, numNodes_node,
      numNodes_leaf]
    push_cast
    ring_nf
    rfl

/-- With `[LinearOrder α]`, for `h1 h2 hs1 hs2 : BinaryTree α` and
`x1 x2 : α` satisfying the equation hypotheses
`h1 = .node x1 hs1 .nil` and `h2 = .node x2 hs2 .nil`,
`phiTree (merge h1 h2) - phiTree h1 - phiTree h2 ≤
Real.logb 2 (((numNodes h1 + numNodes h2 : ℕ) : ℝ)) + 1`.
These hypotheses give the two nonempty node shapes; they are not
stated as `isRoot` hypotheses.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `ΔΦ_merge`.) -/
theorem deltaPhi_merge [LinearOrder α] {h1 h2 : BinaryTree α} (hs1 hs2 : BinaryTree α)
    (x1 x2 : α) (hh1 : h1 = .node x1 hs1 .nil)
    (hh2 : h2 = .node x2 hs2 .nil) :
    phiTree (merge h1 h2) - phiTree h1 - phiTree h2
      ≤ Real.logb 2 ((numNodes h1 + numNodes h2 : ℕ) : ℝ) + 1 := by
  subst hh1 hh2
  have h := Real.ld_le_2ld (Nat.cast_nonneg (numNodes hs1)) (Nat.cast_nonneg (numNodes hs2))
  simp only [merge_node_node, phiTree_link, phiTree_node, phiTree_leaf, numNodes_node,
    numNodes_leaf]
  push_cast
  ring_nf at h ⊢
  linarith

/-- With `[LinearOrder α]`, for every `hs1 hs2 hs : BinaryTree α` and
`x y : α`,
`phiTree (pass1 (.node x hs1 (.node y hs2 hs))) -
phiTree (.node x hs1 (.node y hs2 hs)) =
phiTree (pass1 hs) +
Real.logb 2 (((numNodes hs1 + numNodes hs2 + 1 : ℕ) : ℝ)) -
phiTree hs -
Real.logb 2 (((numNodes hs2 + numNodes hs + 1 : ℕ) : ℝ))`.
(Standalone form of a step in the `ΔΦ_pass1` proof in
`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`.) -/
theorem phiTree_pass1_diff [LinearOrder α] (hs1 hs2 hs : BinaryTree α) (x y : α) :
    phiTree (pass1 (.node x hs1 (.node y hs2 hs))) - phiTree (.node x hs1 (.node y hs2 hs))
      = phiTree (pass1 hs) + Real.logb 2 ((numNodes hs1 + numNodes hs2 + 1 : ℕ) : ℝ)
        - phiTree hs - Real.logb 2 ((numNodes hs2 + numNodes hs + 1 : ℕ) : ℝ) := by
  simp only [pass1_cons2, phiTree_link, phiTree_node, numNodes_node, size_pass1]
  push_cast
  ring_nf

/-- With `[LinearOrder α]`, for every `hs : BinaryTree α`,
`phiTree (pass1 hs) - phiTree hs ≤
2 * Real.logb 2 ((numNodes hs : ℝ) + 1) - (len hs : ℝ) + 2`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `ΔΦ_pass1`.) -/
theorem deltaPhi_pass1 [LinearOrder α] (hs : BinaryTree α) :
    phiTree (pass1 hs) - phiTree hs
      ≤ 2 * Real.logb 2 ((numNodes hs : ℝ) + 1) - (len hs : ℝ) + 2 := by
  induction hs using spinePairInduction with
  | nil => simp [pass1_leaf, phiTree_leaf, len_leaf]
  | single x l =>
    have := logb_nonneg (a := (numNodes (.node x l .nil) : ℝ) + 1)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
    rw [pass1_node_leaf, sub_self, len_node, len_leaf]
    push_cast
    linarith
  | pair x hs1 y hs2 hs ih =>
    have hstep := phiTree_pass1_diff hs1 hs2 hs x y
    have hsum := Real.ld_sum_inequality (x := numNodes hs1 + numNodes hs2 + 1)
      (y := numNodes hs + 1) (by positivity) (by positivity)
    have hmono1 := logb_mono (a := numNodes hs + 1) (b := numNodes hs2 + numNodes hs + 1)
      (by positivity) (by linarith [(numNodes hs2).cast_nonneg (α := ℝ)])
    have hmono2 := logb_mono (a := numNodes hs1 + numNodes hs2 + 1 + (numNodes hs + 1))
      (b := (numNodes (.node x hs1 (.node y hs2 hs)) : ℝ) + 1) (by positivity)
      (by simp only [numNodes_node]; push_cast; linarith)
    rw [hstep, len_node, len_node]
    push_cast
    linarith

/-- With `[LinearOrder α]`, for `hs : BinaryTree α` satisfying
`hs ≠ .nil`,
`phiTree (pass2 hs) - phiTree hs ≤ Real.logb 2 (numNodes hs : ℝ)`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `ΔΦ_pass2`.) -/
theorem deltaPhi_pass2 [LinearOrder α] {hs : BinaryTree α} (hne : hs ≠ .nil) :
    phiTree (pass2 hs) - phiTree hs ≤ Real.logb 2 (numNodes hs : ℝ) := by
  induction hs with
  | nil => exact absurd rfl hne
  | node x hs1 hs' _ ih =>
    cases hs' with
    | nil =>
      rw [pass2_cons, pass2_leaf, link_node_leaf, sub_self]
      exact logb_nonneg (by simp)
    | node y hs2 r =>
      obtain ⟨hs3, a, hpass⟩ := pass2_struct (hs1 := hs2) (x := y) (hs := r)
      have ih := ih (by simp)
      have hsize := size_pass2 (.node y hs2 r)
      rw [hpass] at ih hsize
      have hcast : (numNodes hs3 : ℝ) = numNodes hs2 + numNodes r := by
        simp only [numNodes_node, numNodes_leaf] at hsize
        exact_mod_cast (by omega : numNodes hs3 = numNodes hs2 + numNodes r)
      have hmono := logb_mono (a := (numNodes hs1 : ℝ) + (numNodes hs2 + numNodes r) + 1)
        (b := numNodes (.node x hs1 (.node y hs2 r))) (by positivity)
        (by simp only [numNodes_node]; push_cast; linarith)
      rw [pass2_cons, hpass, phiTree_link]
      simp only [phiTree_node, phiTree_leaf, numNodes_node, numNodes_leaf] at ih hmono ⊢
      push_cast at ih hmono ⊢
      rw [hcast] at ih ⊢
      ring_nf at ih hmono ⊢
      linarith

/-- With `[LinearOrder α]`, for every `hs : BinaryTree α`, including
`.nil`, `phiTree (pass2 hs) - phiTree hs ≤
Real.logb 2 ((numNodes hs : ℝ) + 1)`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `ΔΦ_pass2'`.) -/
theorem deltaPhi_pass2' [LinearOrder α] (hs : BinaryTree α) :
    phiTree (pass2 hs) - phiTree hs ≤ Real.logb 2 ((numNodes hs : ℝ) + 1) := by
  cases hs with
  | nil => simp [pass2_leaf, phiTree_leaf]
  | node x hs1 hs' =>
    refine (deltaPhi_pass2 (hs := .node x hs1 hs') (by simp)).trans
      (logb_mono ?_ (by linarith))
    simp only [numNodes_node]
    push_cast
    positivity

/-- With `[LinearOrder α]`, for every `hs : BinaryTree α` and `x : α`,
`phiTree (delMin (.node x hs .nil)) - phiTree (.node x hs .nil) ≤
2 * Real.logb 2 ((numNodes hs : ℝ) + 1) - (len hs : ℝ) + 2`.
The bound is in terms of the left subtree `hs`; the right subtree in
the statement is `.nil`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `ΔΦ_del_min`.) -/
theorem deltaPhi_delMin [LinearOrder α] (hs : BinaryTree α) (x : α) :
    phiTree (delMin (.node x hs .nil)) - phiTree (.node x hs .nil)
      ≤ 2 * Real.logb 2 ((numNodes hs : ℝ) + 1) - (len hs : ℝ) + 2 := by
  have h1 := deltaPhi_pass1 hs
  have h2 := deltaPhi_pass2' (pass1 hs)
  rw [size_pass1] at h2
  simp only [delMin_node, phiTree_node, phiTree_leaf, numNodes_node, numNodes_leaf]
  push_cast
  simp only [add_zero]
  linarith

/-- With `[LinearOrder α]`, for every `t : BinaryTree α`,
`len (link t) ≤ len t` in `ℕ`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `len_link`.) -/
theorem len_link [LinearOrder α] (t : BinaryTree α) : len (link t) ≤ len t := by
  match t with
  | .nil | .node _ _ .nil => rfl
  | .node x l (.node y m r) =>
    obtain ⟨_, _, h⟩ := link_struct (hsx := l) (x := x) (hsy := m) (y := y) (hs := r)
    rw [h, len_node, len_node, len_node]
    omega

/-- With `[LinearOrder α]`, for every `h : BinaryTree α`,
`len (pass1 h) ≤ len h` in `ℕ`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `pass1_len`.) -/
theorem pass1_len [LinearOrder α] (h : BinaryTree α) : len (pass1 h) ≤ len h := by
  induction h using spinePairInduction with
  | nil | single => rfl
  | pair x l y m hs ih =>
    rw [pass1_cons2]
    refine (len_link _).trans ?_
    simp only [len_node]
    omega

/-! ### Assigned time functions and amortized bounds -/

/-- The natural-number time assigned to `link`, defined by
`Tlink t = 0` for every `t : BinaryTree α`. This definition takes no
`LinearOrder α` argument.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `T_link_0`.) -/
def Tlink : BinaryTree α → ℕ
  | _ => 0

theorem Tlink_eq_zero (t : BinaryTree α) : Tlink t = 0 := rfl

/-- The natural-number time assigned to `pass1`, defined by
`Tpass1 (.node x l (.node y m hs)) = Tpass1 hs + 1` for every `x`, `l`,
`y`, `m`, and `hs`, and `Tpass1 t = 1` in the remaining cases
`t = .nil` and `t = .node x l .nil`. The recursion is on `hs`, the
right subtree of the second node. This definition takes no
`LinearOrder α` argument.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `T_pass1`.) -/
def Tpass1 : BinaryTree α → ℕ
  | .node _ _ (.node _ _ hs) => Tpass1 hs + 1
  | _ => 1

theorem Tpass1_leaf : Tpass1 (BinaryTree.nil : BinaryTree α) = 1 := by simp [Tpass1]

theorem Tpass1_node_leaf (l : BinaryTree α) (x : α) :
    Tpass1 (.node x l .nil) = 1 := by simp [Tpass1]

theorem Tpass1_cons2 (hsx hsy hs : BinaryTree α) (x y : α) :
    Tpass1 (.node x hsx (.node y hsy hs)) = Tpass1 hs + 1 := by simp [Tpass1]

/-- The natural-number time assigned to `pass2`, defined by
`Tpass2 (.node x l hs) = Tpass2 hs + 1` for every `x`, `l`, and `hs`,
and `Tpass2 .nil = 1`. The recursion is on the right subtree `hs`.
This definition takes no `LinearOrder α` argument.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `T_pass2`.) -/
def Tpass2 : BinaryTree α → ℕ
  | .node _ _ hs => Tpass2 hs + 1
  | .nil => 1

theorem Tpass2_leaf : Tpass2 (BinaryTree.nil : BinaryTree α) = 1 := by simp [Tpass2]

theorem Tpass2_cons (hsx hs : BinaryTree α) (x : α) :
    Tpass2 (.node x hsx hs) = Tpass2 hs + 1 := by simp [Tpass2]

/-- With `[LinearOrder α]`, the natural-number time assigned to
`delMin`, defined by `TdelMin .nil = 0` and
`TdelMin (.node x hs r) = Tpass1 hs + Tpass2 (pass1 hs)` for every
`x`, `hs`, and `r`. There is no `isRoot` hypothesis, no added constant
in the node case, and the right subtree `r` does not occur on the
right-hand side.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `T_del_min`.) -/
def TdelMin [LinearOrder α] : BinaryTree α → ℕ
  | .nil => 0
  | .node _ hs _ => Tpass1 hs + Tpass2 (pass1 hs)

theorem TdelMin_leaf [LinearOrder α] : TdelMin (BinaryTree.nil : BinaryTree α) = 0 := by
  simp [TdelMin]

theorem TdelMin_node [LinearOrder α] (hs : BinaryTree α) (x : α) (r : BinaryTree α) :
    TdelMin (.node x hs r) = Tpass1 hs + Tpass2 (pass1 hs) := by simp [TdelMin]

/-- The natural-number time assigned to `merge`, defined by
`Tmerge h1 h2 = 0` for every `h1 h2 : BinaryTree α`. This definition
takes no `LinearOrder α` argument and has no `isRoot` hypothesis.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `T_merge_0`.) -/
def Tmerge : BinaryTree α → BinaryTree α → ℕ
  | _, _ => 0

theorem Tmerge_eq_zero (h1 h2 : BinaryTree α) : Tmerge h1 h2 = 0 := rfl

/-- The natural-number time assigned to `insert`, defined by
`Tinsert x h = 0` for every `x : α` and `h : BinaryTree α`. This
definition takes no `LinearOrder α` argument and has no `isRoot`
hypothesis. (`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal
Proofs entry `Amortized Complexity`, `T_insert`.) -/
def Tinsert : α → BinaryTree α → ℕ
  | _, _ => 0

theorem Tinsert_eq_zero (x : α) (h : BinaryTree α) : Tinsert x h = 0 := rfl

/-- With `[LinearOrder α]`, for every `hs : BinaryTree α`,
`Tpass2 (pass1 hs) + Tpass1 hs ≤ len hs + 2` in `ℕ`.
(Standalone form of a bound in the `A_del_min` proof in
`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`.) -/
theorem Tpass2_pass1_add_Tpass1 [LinearOrder α] (hs : BinaryTree α) :
    Tpass2 (pass1 hs) + Tpass1 hs ≤ len hs + 2 := by
  induction hs using spinePairInduction with
  | nil | single => rfl
  | pair x l y m hs ih =>
    obtain ⟨_, _, hlink⟩ := link_struct (hsx := l) (x := x) (hsy := m) (y := y) (hs := pass1 hs)
    rw [pass1_cons2, Tpass1_cons2, hlink, Tpass2_cons, len_node, len_node]
    omega

/-- With `[LinearOrder α]`, for `x : α` and `h : BinaryTree α`
satisfying `isRoot h`,
`(Tinsert x h : ℝ) + phiTree (insert x h) - phiTree h ≤
Real.logb 2 ((numNodes h : ℝ) + 1)`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `A_insert`.) -/
theorem A_insert [LinearOrder α] (x : α) {h : BinaryTree α} (hr : isRoot h) :
    (Tinsert x h : ℝ) + phiTree (insert x h) - phiTree h
      ≤ Real.logb 2 ((numNodes h : ℝ) + 1) := by
  rw [Tinsert_eq_zero, Nat.cast_zero, zero_add]
  exact deltaPhi_insert x hr

/-- For every `a b : BinaryTree α`,
`0 ≤ Real.logb 2 (((numNodes a + numNodes b + 1 : ℕ) : ℝ))`.
(Derived here.) -/
theorem logb_nonneg_size_add (a b : BinaryTree α) :
    0 ≤ Real.logb 2 (((numNodes a + numNodes b + 1 : ℕ) : ℝ)) :=
  logb_nonneg (by push_cast; linarith [(numNodes a).cast_nonneg (α := ℝ),
    (numNodes b).cast_nonneg (α := ℝ)])

/-- With `[LinearOrder α]`, for `h1 h2 : BinaryTree α` satisfying
`isRoot h1` and `isRoot h2`,
`(Tmerge h1 h2 : ℝ) + phiTree (merge h1 h2) - phiTree h1 -
phiTree h2 ≤
Real.logb 2 (((numNodes h1 + numNodes h2 + 1 : ℕ) : ℝ)) + 1`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `A_merge`.) -/
theorem A_merge [LinearOrder α] {h1 h2 : BinaryTree α} (h1r : isRoot h1)
    (h2r : isRoot h2) :
    (Tmerge h1 h2 : ℝ) + phiTree (merge h1 h2) - phiTree h1 - phiTree h2
      ≤ Real.logb 2 (((numNodes h1 + numNodes h2 + 1 : ℕ) : ℝ)) + 1 := by
  rw [Tmerge_eq_zero, Nat.cast_zero, zero_add]
  have hnonneg := logb_nonneg_size_add h1 h2
  rcases h1 with _ | ⟨x1, hs1, r1⟩
  · rw [merge_leaf_left, phiTree_leaf]
    linarith
  rcases h2 with _ | ⟨x2, hs2, r2⟩
  · rw [merge_leaf_right, phiTree_leaf]
    linarith
  obtain rfl := (isRoot_node ..).mp h1r
  obtain rfl := (isRoot_node ..).mp h2r
  refine (deltaPhi_merge hs1 hs2 x1 x2 rfl rfl).trans (add_le_add_left (logb_mono ?_ ?_) 1)
  · simp only [numNodes_node]
    push_cast
    positivity
  · push_cast
    linarith

/-- With `[LinearOrder α]`, for `h : BinaryTree α` satisfying
`isRoot h`,
`(TdelMin h : ℝ) + phiTree (delMin h) - phiTree h ≤
2 * Real.logb 2 ((numNodes h : ℝ) + 1) + 4`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `A_del_min`.) -/
theorem A_delMin [LinearOrder α] {h : BinaryTree α} (hr : isRoot h) :
    (TdelMin h : ℝ) + phiTree (delMin h) - phiTree h
      ≤ 2 * Real.logb 2 ((numNodes h : ℝ) + 1) + 4 := by
  cases h with
  | nil => simp [delMin_leaf, TdelMin_leaf, phiTree_leaf]
  | node x hs r =>
    obtain rfl := (isRoot_node ..).mp hr
    have hT : (Tpass2 (pass1 hs) + Tpass1 hs : ℝ) ≤ len hs + 2 := by
      exact_mod_cast Tpass2_pass1_add_Tpass1 hs
    have hphi := deltaPhi_delMin hs x
    have hmono := logb_mono (a := (numNodes hs : ℝ) + 1)
      (b := (numNodes (.node x hs .nil) : ℝ) + 1) (by positivity)
      (by simp only [numNodes_node]; push_cast; linarith)
    rw [TdelMin_node]
    push_cast
    linarith

/-! ### Operation histories -/

/-- With `[LinearOrder α]`, total execution of an `Op α` on a list of
`BinaryTree α` argument states, defined by
`execTree .Empty [] = .nil`,
`execTree (.Insert x) [h] = insert x h`,
`execTree .DelMin [h] = delMin h`, and
`execTree .Merge [h1, h2] = merge h1 h2`. Every other
operation/argument-list pair, including `.Empty` on a nonempty list,
`.Insert x` or `.DelMin` on a list of length other than `1`, and
`.Merge` on a list of length other than `2`, gives `.nil`.
(The specified operation cases are `exec` in
`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`; the fallback is part of this total Lean
definition.) -/
def execTree [LinearOrder α] : Op α → List (BinaryTree α) → BinaryTree α
  | .Empty, [] => .nil
  | .DelMin, [h] => delMin h
  | .Insert x, [h] => insert x h
  | .Merge, [h1, h2] => merge h1 h2
  | _, _ => .nil

theorem execTree_empty [LinearOrder α] :
    execTree (.Empty : Op α) [] = .nil := rfl

theorem execTree_delMin [LinearOrder α] (h : BinaryTree α) :
    execTree (.DelMin : Op α) [h] = delMin h := rfl

theorem execTree_insert [LinearOrder α] (x : α) (h : BinaryTree α) :
    execTree (.Insert x) [h] = insert x h := rfl

theorem execTree_merge [LinearOrder α] (h1 h2 : BinaryTree α) :
    execTree (.Merge : Op α) [h1, h2] = merge h1 h2 := rfl

/-- With `[LinearOrder α]`, the total natural-number cost of an
`Op α` on a list of `BinaryTree α` argument states, defined by
`costTree .Empty ss = 0` for every `ss`,
`costTree (.Insert x) [h] = Tinsert x h`,
`costTree .DelMin [h] = TdelMin h`, and
`costTree .Merge [h1, h2] = Tmerge h1 h2`. Every other
operation/argument-list pair gives `0`.
(The specified operation cases are `cost` in
`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`; the fallback is part of this total Lean
definition.) -/
def costTree [LinearOrder α] : Op α → List (BinaryTree α) → ℕ
  | .Empty, _ => 0
  | .Insert x, [h] => Tinsert x h
  | .DelMin, [h] => TdelMin h
  | .Merge, [h1, h2] => Tmerge h1 h2
  | _, _ => 0

theorem costTree_empty [LinearOrder α] (ss : List (BinaryTree α)) :
    costTree (.Empty : Op α) ss = 0 := rfl

theorem costTree_insert [LinearOrder α] (x : α) (h : BinaryTree α) :
    costTree (.Insert x) [h] = Tinsert x h := rfl

theorem costTree_delMin [LinearOrder α] (h : BinaryTree α) :
    costTree (.DelMin : Op α) [h] = TdelMin h := rfl

theorem costTree_merge [LinearOrder α] (h1 h2 : BinaryTree α) :
    costTree (.Merge : Op α) [h1, h2] = Tmerge h1 h2 := rfl

/-- With `[LinearOrder α]`, the total real-valued per-operation bound
for an `Op α` on a list of `BinaryTree α` argument states, defined by
`UTree .Empty ss = 0` for every `ss`,
`UTree (.Insert x) [h] = Real.logb 2 ((numNodes h : ℝ) + 1)` for
every `x`,
`UTree .DelMin [h] = 2 * Real.logb 2 ((numNodes h : ℝ) + 1) + 4`, and
`UTree .Merge [h1, h2] =
Real.logb 2 (((numNodes h1 + numNodes h2 + 1 : ℕ) : ℝ)) + 1`.
Every other operation/argument-list pair gives `0`.
(The specified operation cases are `U` in
`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`; the fallback is part of this total Lean
definition.) -/
noncomputable def UTree [LinearOrder α] : Op α → List (BinaryTree α) → ℝ
  | .Empty, _ => 0
  | .Insert _, [h] => Real.logb 2 ((numNodes h : ℝ) + 1)
  | .DelMin, [h] => 2 * Real.logb 2 ((numNodes h : ℝ) + 1) + 4
  | .Merge, [h1, h2] => Real.logb 2 (((numNodes h1 + numNodes h2 + 1 : ℕ) : ℝ)) + 1
  | _, _ => 0

theorem UTree_empty [LinearOrder α] (ss : List (BinaryTree α)) :
    UTree (.Empty : Op α) ss = 0 := rfl

theorem UTree_insert [LinearOrder α] (x : α) (h : BinaryTree α) :
    UTree (.Insert x) [h] = Real.logb 2 ((numNodes h : ℝ) + 1) := rfl

theorem UTree_delMin [LinearOrder α] (h : BinaryTree α) :
    UTree (.DelMin : Op α) [h] = 2 * Real.logb 2 ((numNodes h : ℝ) + 1) + 4 := rfl

theorem UTree_merge [LinearOrder α] (h1 h2 : BinaryTree α) :
    UTree (.Merge : Op α) [h1, h2] =
      Real.logb 2 (((numNodes h1 + numNodes h2 + 1 : ℕ) : ℝ)) + 1 := rfl

/-- With `[LinearOrder α]`, the
`AmortizedData (Op α) (BinaryTree α)` value whose data fields are
`arity = arityOp`, `exec = execTree`, `inv = isRoot`,
`cost = costTree`, `Phi = phiTree`, and `U = UTree`. Its proof fields
say that for every `f : Op α` and `ss : List (BinaryTree α)`, if
`∀ s ∈ ss, isRoot s` and `ss.length = arityOp f`, then
`isRoot (execTree f ss)` and
`(costTree f ss : ℝ) + phiTree (execTree f ss) -
(ss.map phiTree).sum ≤ UTree f ss`; they also say that for every
`s : BinaryTree α`, `isRoot s` implies `0 ≤ phiTree s`.
(The `Amortized` interpretation in
`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, with the total fallback values in `execTree`,
`costTree`, and `UTree` as defined in this module.) -/
noncomputable def pairingTreeAmortized [LinearOrder α] :
    AmortizedData (Op α) (BinaryTree α) where
  arity := arityOp
  exec := execTree
  inv := isRoot
  cost := costTree
  Phi := phiTree
  U := UTree
  inv_exec := by
    intro f ss hinv hlen
    cases f with
    | Empty =>
      cases ss with
      | nil => exact trivial
      | cons _ _ => simp [arityOp] at hlen
    | Insert x =>
      cases ss with
      | nil => simp [arityOp] at hlen
      | cons h ss =>
        cases ss with
        | nil =>
          change isRoot (insert x h)
          exact isRoot_insert
        | cons _ _ => simp [arityOp] at hlen
    | DelMin =>
      cases ss with
      | nil => simp [arityOp] at hlen
      | cons h ss =>
        cases ss with
        | nil =>
          have hh : isRoot h := hinv h (by simp)
          change isRoot (delMin h)
          exact isRoot_delMin hh
        | cons _ _ => simp [arityOp] at hlen
    | Merge =>
      cases ss with
      | nil => simp [arityOp] at hlen
      | cons h1 ss =>
        cases ss with
        | nil => simp [arityOp] at hlen
        | cons h2 ss =>
          cases ss with
          | nil =>
            have hh1 : isRoot h1 := hinv h1 (by simp)
            have hh2 : isRoot h2 := hinv h2 (by simp)
            change isRoot (merge h1 h2)
            exact isRoot_merge hh1 hh2
          | cons _ _ => simp [arityOp] at hlen
  ppos := by
    intro s _
    exact phiTree_nonneg s
  U_bound := by
    intro f ss hinv hlen
    cases f with
    | Empty =>
      cases ss with
      | nil => simp [costTree, execTree, UTree, phiTree_leaf]
      | cons _ _ => simp [arityOp] at hlen
    | Insert x =>
      cases ss with
      | nil => simp [arityOp] at hlen
      | cons h ss =>
        cases ss with
        | nil =>
          have hh : isRoot h := hinv h (by simp)
          rw [show costTree (.Insert x) [h] = Tinsert x h from rfl,
            show execTree (.Insert x) [h] = insert x h from rfl,
            show UTree (.Insert x) [h] =
              Real.logb 2 ((numNodes h : ℝ) + 1) from rfl,
            show ([h].map phiTree).sum = phiTree h from by simp]
          exact A_insert x hh
        | cons _ _ => simp [arityOp] at hlen
    | DelMin =>
      cases ss with
      | nil => simp [arityOp] at hlen
      | cons h ss =>
        cases ss with
        | nil =>
          have hh : isRoot h := hinv h (by simp)
          rw [show costTree (.DelMin : Op α) [h] = TdelMin h from rfl,
            show execTree (.DelMin : Op α) [h] = delMin h from rfl,
            show UTree (.DelMin : Op α) [h] =
              2 * Real.logb 2 ((numNodes h : ℝ) + 1) + 4 from rfl,
            show ([h].map phiTree).sum = phiTree h from by simp]
          exact A_delMin hh
        | cons _ _ => simp [arityOp] at hlen
    | Merge =>
      cases ss with
      | nil => simp [arityOp] at hlen
      | cons h1 ss =>
        cases ss with
        | nil => simp [arityOp] at hlen
        | cons h2 ss =>
          cases ss with
          | nil =>
            have hh1 : isRoot h1 := hinv h1 (by simp)
            have hh2 : isRoot h2 := hinv h2 (by simp)
            rw [show costTree (.Merge : Op α) [h1, h2] = Tmerge h1 h2 from rfl,
              show execTree (.Merge : Op α) [h1, h2] = merge h1 h2 from rfl,
              show UTree (.Merge : Op α) [h1, h2] =
                Real.logb 2 (((numNodes h1 + numNodes h2 + 1 : ℕ) : ℝ)) + 1 from rfl,
              show ([h1, h2].map phiTree).sum = phiTree h1 + phiTree h2 from by simp,
              ← sub_sub]
            exact A_merge hh1 hh2
          | cons _ _ => simp [arityOp] at hlen

/-- With `[LinearOrder α]`, for `ot : RoseTree (Op α)` satisfying
`wf pairingTreeAmortized ot`,
`cost_sum pairingTreeAmortized ot ≤ U_sum pairingTreeAmortized ot`.
Here `cost_sum` and `U_sum` sum the assigned `costTree` and `UTree`
values over the history `ot`.
(The shared framework theorem `t_sum_le_U_sum`, instantiated at
`pairingTreeAmortized`.) -/
theorem pairingTree_t_sum_le_U_sum [LinearOrder α] (ot : RoseTree (Op α))
    (hwf : wf pairingTreeAmortized ot) :
    cost_sum pairingTreeAmortized ot ≤ U_sum pairingTreeAmortized ot :=
  t_sum_le_U_sum pairingTreeAmortized hwf

end Tree

namespace List2

/-! ### Size and potential -/

/- The mutually defined natural-number size functions:
`szHp (.mk x hs) = szList hs + 1`, `szList [] = 0`, and
`szList (.mk x hsl :: hsr) = szList hsl + szList hsr + 1`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, §23.2;
`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `sz`.) -/
mutual
def szHp : Hp α → ℕ
  | .mk _ hs => szList hs + 1
def szList : List (Hp α) → ℕ
  | [] => 0
  | .mk x hsl :: hsr => szList hsl + szList hsr + 1
end

theorem szHp_eq (x : α) (hs : List (Hp α)) :
    szHp (.mk x hs) = szList hs + 1 := rfl

theorem szList_nil : szList ([] : List (Hp α)) = 0 := by simp [szList]

theorem szList_cons (x : α) (hsl hsr : List (Hp α)) :
    szList (.mk x hsl :: hsr) = szList hsl + szList hsr + 1 := by
  simp [szList]

/-- The size of a `Heap α`, defined by `szHeap none = 0` and
`szHeap (some h) = szHp h` for every `h : Hp α`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `size_heap`.) -/
def szHeap : Heap α → ℕ
  | none => 0
  | some h => szHp h

@[simp] theorem szHeap_none : szHeap (none : Heap α) = 0 := rfl

@[simp] theorem szHeap_some (h : Hp α) : szHeap (some h) = szHp h := rfl

theorem szList_eq_sizeHpList (hs : List (Hp α)) :
    szList hs = sizeHpList hs := by
  match hs with
  | [] => rw [szList_nil, sizeHpList_nil]
  | .mk x hsl :: hs' =>
    have := szList_eq_sizeHpList hsl
    have := szList_eq_sizeHpList hs'
    rw [szList_cons, sizeHpList_cons, sizeHp_eq]
    omega

theorem szHp_eq_sizeHp (h : Hp α) : szHp h = sizeHp h := by
  obtain ⟨x, hs⟩ := h
  rw [szHp_eq, szList_eq_sizeHpList, sizeHp_eq]
  omega

theorem szHp_pos (h : Hp α) : 0 < szHp h := by
  rw [szHp_eq_sizeHp]; exact sizeHp_pos h

theorem szList_singleton (h : Hp α) : szList [h] = szHp h := by
  obtain ⟨x, hs⟩ := h
  rw [szList_cons, szList_nil, szHp_eq]

/- The mutually defined real-valued potential functions:
`phiHp (.mk x hs) = phiList hs + Real.logb 2 ((szList hs : ℝ) + 1)`,
`phiList [] = 0`, and
`phiList (.mk x hsl :: hsr) = phiList hsl + phiList hsr +
Real.logb 2 ((szList hsl : ℝ) + (szList hsr : ℝ) + 1)`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, §23.2;
`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `Φ`.) -/
mutual
noncomputable def phiHp : Hp α → ℝ
  | .mk _ hs => phiList hs + Real.logb 2 ((szList hs : ℝ) + 1)
noncomputable def phiList : List (Hp α) → ℝ
  | [] => 0
  | .mk _ hsl :: hsr =>
    phiList hsl + phiList hsr + Real.logb 2 ((szList hsl : ℝ) + (szList hsr : ℝ) + 1)
end

theorem phiHp_eq (x : α) (hs : List (Hp α)) :
    phiHp (.mk x hs) = phiList hs + Real.logb 2 ((szList hs : ℝ) + 1) := rfl

theorem phiList_nil : phiList ([] : List (Hp α)) = 0 := by simp [phiList]

theorem phiList_cons (x : α) (hsl hsr : List (Hp α)) :
    phiList (.mk x hsl :: hsr) =
      phiList hsl + phiList hsr +
        Real.logb 2 ((szList hsl : ℝ) + (szList hsr : ℝ) + 1) := by
  simp [phiList]

/-- The potential of a `Heap α`, defined by `phiHeap none = 0` and
`phiHeap (some h) = phiHp h` for every `h : Hp α`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `Φ_heap`.) -/
noncomputable def phiHeap : Heap α → ℝ
  | none => 0
  | some h => phiHp h

@[simp] theorem phiHeap_none : phiHeap (none : Heap α) = 0 := rfl

@[simp] theorem phiHeap_some (h : Hp α) : phiHeap (some h) = phiHp h := rfl

theorem phiList_singleton (h : Hp α) : phiList [h] = phiHp h := by
  obtain ⟨x, hs⟩ := h
  simp [phiList_cons, phiList_nil, phiHp_eq, szList_nil]

/-! ### Pairing heaps as binary trees -/

/- The mutually defined maps to Mathlib `BinaryTree α`:
`trees [] = .nil`,
`trees (.mk x lhs :: rhs) = .node x (trees lhs) (trees rhs)`, and
`treeHp (.mk x hs) = .node x (trees hs) .nil`. The node arguments are
in Mathlib's order: value, left subtree, right subtree.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*,
§23.3, `trees`.) -/
mutual
def trees : List (Hp α) → BinaryTree α
  | [] => .nil
  | .mk x lhs :: rhs => .node x (trees lhs) (trees rhs)
def treeHp : Hp α → BinaryTree α
  | .mk x hs => .node x (trees hs) .nil
end

theorem trees_nil : trees ([] : List (Hp α)) = BinaryTree.nil := by
  simp [trees]

theorem trees_cons (x : α) (lhs rhs : List (Hp α)) :
    trees (.mk x lhs :: rhs) = BinaryTree.node x (trees lhs) (trees rhs) := by
  simp [trees]

/-- For every `hs : List (Hp α)`,
`numNodes (trees hs) = szList hs` in `ℕ`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, §23.3,
where `sz hs = |trees hs|` is given as an alternative definition;
here `szList` is defined recursively, so the declaration is this
proved equation.) -/
theorem numNodes_trees (hs : List (Hp α)) :
    numNodes (trees hs) = szList hs := by
  induction hs using List_size_ind with
  | step hs ih =>
    cases hs with
    | nil => rw [trees_nil, Tree.numNodes_leaf, szList_nil]
    | cons h hs =>
      obtain ⟨x, lhs⟩ := h
      have hsz1 : sizeHpList lhs < sizeHpList (.mk x lhs :: hs) := by
        rw [sizeHpList_cons, sizeHp_eq]; omega
      have hsz2 : sizeHpList hs < sizeHpList (.mk x lhs :: hs) := by
        rw [sizeHpList_cons, sizeHp_eq]; have := sizeHp_pos (.mk x lhs); omega
      rw [trees_cons, Tree.numNodes_node, ih lhs hsz1, ih hs hsz2, szList_cons]

/-- For every `hs : List (Hp α)`,
`Tree.phiTree (trees hs) = phiList hs`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, §23.3,
in the derivation of the potential through `trees`; here `phiList`
and `Tree.phiTree` are defined separately, so the declaration is
this proved equation.) -/
theorem phiTree_trees (hs : List (Hp α)) :
    Tree.phiTree (trees hs) = phiList hs := by
  induction hs using List_size_ind with
  | step hs ih =>
    cases hs with
    | nil => rw [trees_nil, Tree.phiTree_leaf, phiList_nil]
    | cons h hs =>
      obtain ⟨x, lhs⟩ := h
      have hsz1 : sizeHpList lhs < sizeHpList (.mk x lhs :: hs) := by
        rw [sizeHpList_cons, sizeHp_eq]; omega
      have hsz2 : sizeHpList hs < sizeHpList (.mk x lhs :: hs) := by
        rw [sizeHpList_cons, sizeHp_eq]; have := sizeHp_pos (.mk x lhs); omega
      have hsize : numNodes (BinaryTree.node x (trees lhs) (trees hs)) =
          szList lhs + szList hs + 1 := by
        rw [Tree.numNodes_node, numNodes_trees, numNodes_trees]
      rw [trees_cons, Tree.phiTree_node, ih lhs hsz1, ih hs hsz2, phiList_cons]
      have hlog : Real.logb 2 ((numNodes (BinaryTree.node x (trees lhs) (trees hs)) : ℝ)) =
          Real.logb 2 ((szList lhs : ℝ) + (szList hs : ℝ) + 1) := by
        congr 1
        rw [hsize]
        push_cast
        ring
      rw [hlog]
      ac_rfl

/-- For every `h : Hp α`, `szHp h = numNodes (treeHp h)` in `ℕ`.
(Derived here from the `trees` representation in T. Nipkow (ed.),
*Functional Data Structures and Algorithms*, §23.3.) -/
theorem szHp_tree (h : Hp α) : szHp h = numNodes (treeHp h) := by
  obtain ⟨x, hs⟩ := h
  change szHp (.mk x hs) = numNodes (BinaryTree.node x (trees hs) BinaryTree.nil)
  rw [Tree.numNodes_node, Tree.numNodes_leaf, numNodes_trees, szHp_eq]

/-- For every `h : Hp α`, `phiHp h = Tree.phiTree (treeHp h)`.
(Derived here from the `trees` representation in T. Nipkow (ed.),
*Functional Data Structures and Algorithms*, §23.3.) -/
theorem phiHp_tree (h : Hp α) : phiHp h = Tree.phiTree (treeHp h) := by
  obtain ⟨x, hs⟩ := h
  change phiHp (.mk x hs) = Tree.phiTree (BinaryTree.node x (trees hs) BinaryTree.nil)
  rw [Tree.phiTree_node, Tree.phiTree_leaf, phiTree_trees, phiHp_eq]
  have hsize : numNodes (BinaryTree.node x (trees hs) BinaryTree.nil) = szList hs + 1 := by
    rw [Tree.numNodes_node, Tree.numNodes_leaf, numNodes_trees]
  have hlog : Real.logb 2 ((numNodes (BinaryTree.node x (trees hs) BinaryTree.nil) : ℝ)) =
      Real.logb 2 ((szList hs : ℝ) + 1) := by
    congr 1
    rw [hsize]
    push_cast
    ring
  rw [hlog]
  ring

/-- For any element type `α`, map `none : Heap α` to the empty tree and `some h` to `treeHp h`. -/
private def treeHeap : Heap α → BinaryTree α
  | none => .nil
  | some h => treeHp h

private theorem szHeap_tree (ho : Heap α) : szHeap ho = numNodes (treeHeap ho) := by
  cases ho with
  | none => rfl
  | some h => exact szHp_tree h

private theorem phiHeap_tree (ho : Heap α) : phiHeap ho = Tree.phiTree (treeHeap ho) := by
  cases ho with
  | none => rfl
  | some h => exact phiHp_tree h

private theorem isRoot_treeHeap (ho : Heap α) : Tree.isRoot (treeHeap ho) := by
  rcases ho with _ | ⟨x, hs⟩
  · trivial
  · rfl

private theorem len_trees (hs : List (Hp α)) : Tree.len (trees hs) = hs.length := by
  induction hs with
  | nil => rw [trees_nil, Tree.len_leaf, List.length_nil]
  | cons h hs ih =>
    obtain ⟨x, l⟩ := h
    rw [trees_cons, Tree.len_node, ih, List.length_cons, Nat.add_comm]

private theorem treeHp_eq (h : Hp α) : treeHp h = trees [h] := by
  obtain ⟨x, hs⟩ := h
  rw [trees_cons, trees_nil]
  rfl

private theorem trees_link [LinearOrder α] (h1 h2 : Hp α) (hs : List (Hp α)) :
    trees (link h1 h2 :: hs) = Tree.link (trees (h1 :: h2 :: hs)) := by
  obtain ⟨x1, hs1⟩ := h1
  obtain ⟨x2, hs2⟩ := h2
  by_cases hc : x1 < x2
  · simp only [link_eq_pos hc, trees_cons, Tree.link_eq_pos hc]
  · simp only [link_eq_neg hc, trees_cons, Tree.link_eq_neg hc]

private theorem trees_pass1 [LinearOrder α] (hs : List (Hp α)) :
    trees (pass1 hs) = Tree.pass1 (trees hs) := by
  induction hs using List.twoStepInduction with
  | nil => rw [pass1_nil, trees_nil, Tree.pass1_leaf]
  | singleton h =>
    obtain ⟨x, hs⟩ := h
    rw [pass1_single, trees_cons, trees_nil, Tree.pass1_node_leaf]
  | cons_cons h1 h2 hs ih _ =>
    obtain ⟨x1, hs1⟩ := h1
    obtain ⟨x2, hs2⟩ := h2
    simp only [pass1_cons2, trees_link, trees_cons, Tree.pass1_cons2, ih]

private theorem treeHeap_pass2 [LinearOrder α] (hs : List (Hp α)) :
    treeHeap (pass2 hs) = Tree.pass2 (trees hs) := by
  induction hs with
  | nil => rw [trees_nil]; rfl
  | cons h hs ih =>
    obtain ⟨x, l⟩ := h
    rw [trees_cons, Tree.pass2_cons, ← ih, pass2_cons]
    rcases pass2 hs with _ | ⟨y, m⟩
    · rfl
    · change treeHp (link (.mk x l) (.mk y m)) = _
      rw [treeHp_eq, trees_link]
      simp only [trees_cons, trees_nil]
      rfl

private theorem treeHeap_insert [LinearOrder α] (x : α) (ho : Heap α) :
    treeHeap (insert x ho) = Tree.insert x (treeHeap ho) := by
  rcases ho with _ | ⟨y, m⟩
  · change treeHp (.mk x []) = _
    rw [treeHp_eq, trees_cons, trees_nil]
    rfl
  · change treeHp (link (.mk x []) (.mk y m)) = _
    rw [treeHp_eq, trees_link]
    simp only [trees_cons, trees_nil]
    rfl

theorem phiList_nonneg (hs : List (Hp α)) : 0 ≤ phiList hs :=
  phiTree_trees hs ▸ Tree.phiTree_nonneg _

theorem phiHp_nonneg (h : Hp α) : 0 ≤ phiHp h :=
  phiHp_tree h ▸ Tree.phiTree_nonneg _

theorem phiHeap_nonneg (ho : Heap α) : 0 ≤ phiHeap ho :=
  phiHeap_tree ho ▸ Tree.phiTree_nonneg _

/-- With `[LinearOrder α]`, for every `h1 h2 : Hp α`,
`szList (hps (link h1 h2)) = szHp h1 + szHp h2 - 1` in `ℕ`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `sz_hps_link`.) -/
theorem szList_hps_link [LinearOrder α] (h1 h2 : Hp α) :
    szList (hps (link h1 h2)) = szHp h1 + szHp h2 - 1 := by
  obtain ⟨x1, hs1⟩ := h1
  obtain ⟨x2, hs2⟩ := h2
  rw [link]
  split <;> simp only [hps_mk, szList_cons, szHp_eq] <;> omega

theorem szHp_link [LinearOrder α] (h1 h2 : Hp α) :
    szHp (link h1 h2) = szHp h1 + szHp h2 := by
  obtain ⟨x1, hs1⟩ := h1
  obtain ⟨x2, hs2⟩ := h2
  rw [link]
  split <;> simp only [szList_cons, szHp_eq] <;> omega

/-- With `[LinearOrder α]`, for every `h1 h2 : Hp α`,
`phiHp (link h1 h2) = phiList (hps h1) + phiList (hps h2) +
Real.logb 2 ((szHp h1 : ℝ) + (szHp h2 : ℝ) - 1) +
Real.logb 2 ((szHp h1 : ℝ) + (szHp h2 : ℝ))`.
(Identity (\*) in the proof of Lemma 23.3 in T. Nipkow (ed.),
*Functional Data Structures and Algorithms*, §23.2.) -/
theorem phiHp_link [LinearOrder α] (h1 h2 : Hp α) :
    phiHp (link h1 h2) =
      phiList (hps h1) + phiList (hps h2) +
        Real.logb 2 ((szHp h1 : ℝ) + (szHp h2 : ℝ) - 1) +
        Real.logb 2 ((szHp h1 : ℝ) + (szHp h2 : ℝ)) := by
  obtain ⟨x1, hs1⟩ := h1
  obtain ⟨x2, hs2⟩ := h2
  rw [link]
  split <;> simp only [phiHp_eq, phiList_cons, szList_cons, szHp_eq, hps_mk] <;> push_cast <;>
    ring_nf

private theorem phiHp_eq_hps (h : Hp α) :
    phiHp h = phiList (hps h) + Real.logb 2 (szHp h : ℝ) := by
  obtain ⟨x, hs⟩ := h
  simp [phiHp_eq, szHp_eq]

/-- With `[LinearOrder α]`, for every `h1 h2 : Hp α`,
`phiHp (link h1 h2) - phiHp h1 - phiHp h2 ≤
2 * Real.logb 2 ((szHp h1 : ℝ) + (szHp h2 : ℝ))`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `ΔΦ_link`.) -/
theorem deltaPhi_link [LinearOrder α] (h1 h2 : Hp α) :
    phiHp (link h1 h2) - phiHp h1 - phiHp h2 ≤
      2 * Real.logb 2 ((szHp h1 : ℝ) + (szHp h2 : ℝ)) := by
  have hp1 : (1 : ℝ) ≤ szHp h1 := by exact_mod_cast szHp_pos h1
  have hp2 : (1 : ℝ) ≤ szHp h2 := by exact_mod_cast szHp_pos h2
  have hmono := Tree.logb_mono (a := (szHp h1 : ℝ) + szHp h2 - 1)
    (b := (szHp h1 : ℝ) + szHp h2) (by linarith) (by linarith)
  rw [phiHp_link, phiHp_eq_hps, phiHp_eq_hps]
  linarith [Tree.logb_nonneg hp1, Tree.logb_nonneg hp2]

/-- With `[LinearOrder α]`, for every `x : α` and `ho : Heap α`,
`phiHeap (insert x ho) - phiHeap ho ≤
Real.logb 2 ((szHeap ho : ℝ) + 1)`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `ΔΦ_insert`.) -/
theorem deltaPhi_insert [LinearOrder α] (x : α) (ho : Heap α) :
    phiHeap (insert x ho) - phiHeap ho ≤ Real.logb 2 ((szHeap ho : ℝ) + 1) := by
  rw [phiHeap_tree, phiHeap_tree, szHeap_tree, treeHeap_insert]
  exact Tree.deltaPhi_insert x (isRoot_treeHeap ho)

/-! ### Size lemmas for the passes and a link-potential equation -/

theorem szList_pass1 [LinearOrder α] (hs : List (Hp α)) :
    szList (pass1 hs) = szList hs := by
  rw [← numNodes_trees, trees_pass1, Tree.size_pass1, numNodes_trees]

/-- With `[LinearOrder α]`, for every `h1 h2 : Hp α`,
`phiList (hps (link h1 h2)) = phiList (hps h1) + phiList (hps h2) +
Real.logb 2 ((szHp h1 : ℝ) + (szHp h2 : ℝ) - 1)`.
(Derived here from the link-potential identity `phiHp_link`.) -/
theorem phiList_hps_link [LinearOrder α] (h1 h2 : Hp α) :
    phiList (hps (link h1 h2)) =
      phiList (hps h1) + phiList (hps h2) +
        Real.logb 2 ((szHp h1 : ℝ) + (szHp h2 : ℝ) - 1) := by
  have h := phiHp_link h1 h2
  rw [phiHp_eq_hps, szHp_link, Nat.cast_add] at h
  exact add_right_cancel h

theorem szList_pass2 [LinearOrder α] (hs : List (Hp α)) :
    szHeap (pass2 hs) = szList hs := by
  rw [szHeap_tree, treeHeap_pass2, Tree.size_pass2, numNodes_trees]

/-! ### Potential change in `pass1` -/

/-- With `[LinearOrder α]`, for every `hs : List (Hp α)`,
`phiList (pass1 hs) - phiList hs ≤
2 * Real.logb 2 ((szList hs : ℝ) + 1) - (hs.length : ℝ) + 2`.
(Lemma 23.2 in T. Nipkow (ed.), *Functional Data Structures and
Algorithms*, §23.2; `Pairing_Heap_List2_Analysis.thy`, Archive of
Formal Proofs entry `Amortized Complexity`, `ΔΦ_pass1`.) -/
theorem deltaPhi_pass1 [LinearOrder α] (hs : List (Hp α)) :
    phiList (pass1 hs) - phiList hs ≤
      2 * Real.logb 2 ((szList hs : ℝ) + 1) - (hs.length : ℝ) + 2 := by
  have h := Tree.deltaPhi_pass1 (trees hs)
  rwa [← trees_pass1, phiTree_trees, phiTree_trees, numNodes_trees, len_trees] at h

/-! ### Potential change in `pass2` and `delMin` -/

theorem szList_pos_of_ne_nil {hs : List (Hp α)}
    (hne : hs ≠ []) : 0 < szList hs := by
  cases hs with
  | nil => exact absurd rfl hne
  | cons h hs =>
    obtain ⟨x, hsl⟩ := h
    rw [szList_cons]
    omega

/-- With `[LinearOrder α]`, for `hs : List (Hp α)` satisfying
`hs ≠ []`,
`phiHeap (pass2 hs) - phiList hs ≤ Real.logb 2 (szList hs : ℝ)`.
(Lemma 23.3 in T. Nipkow (ed.), *Functional Data Structures and
Algorithms*, §23.2; `Pairing_Heap_List2_Analysis.thy`, Archive of
Formal Proofs entry `Amortized Complexity`, `ΔΦ_pass2`.) -/
theorem deltaPhi_pass2 [LinearOrder α] {hs : List (Hp α)} (hne : hs ≠ []) :
    phiHeap (pass2 hs) - phiList hs ≤ Real.logb 2 (szList hs : ℝ) := by
  have h := Tree.deltaPhi_pass2 (hs := trees hs) (by
    rcases hs with _ | ⟨⟨x, l⟩, hs⟩
    · exact absurd rfl hne
    · simp [trees_cons])
  rwa [← treeHeap_pass2, ← phiHeap_tree, phiTree_trees, numNodes_trees] at h

/-- With `[LinearOrder α]`, for every `hs : List (Hp α)`, including
`[]`, `phiHeap (pass2 hs) - phiList hs ≤
Real.logb 2 ((szList hs : ℝ) + 1)`.
(Corollary 23.4 in T. Nipkow (ed.), *Functional Data Structures and
Algorithms*, §23.2; `Pairing_Heap_List2_Analysis.thy`, Archive of
Formal Proofs entry `Amortized Complexity`, `ΔΦ_pass2'`.) -/
theorem deltaPhi_pass2' [LinearOrder α] (hs : List (Hp α)) :
    phiHeap (pass2 hs) - phiList hs ≤ Real.logb 2 ((szList hs : ℝ) + 1) := by
  have h := Tree.deltaPhi_pass2' (trees hs)
  rwa [← treeHeap_pass2, ← phiHeap_tree, phiTree_trees, numNodes_trees] at h

/-- With `[LinearOrder α]`, for every `h : Hp α`,
`phiHeap (delMin (some h)) - phiHeap (some h) ≤
2 * Real.logb 2 ((szList (hps h) : ℝ) + 1) -
((hps h).length : ℝ) + 2`.
The child list in the bound is `hps h`.
(Theorem 23.1 in T. Nipkow (ed.), *Functional Data Structures and
Algorithms*, §23.2; `Pairing_Heap_List2_Analysis.thy`, Archive of
Formal Proofs entry `Amortized Complexity`.) -/
theorem deltaPhi_delMin [LinearOrder α] (h : Hp α) :
    phiHeap (delMin (some h)) - phiHeap (some h) ≤
      2 * Real.logb 2 ((szList (hps h) : ℝ) + 1) - ((hps h).length : ℝ) + 2 := by
  obtain ⟨x, hs⟩ := h
  rw [delMin, phiHeap_tree, treeHeap_pass2, trees_pass1, phiHeap_some, phiHp_tree,
    hps_mk, ← numNodes_trees, ← len_trees]
  exact Tree.deltaPhi_delMin (trees hs) x

/-! ### Amortized bounds for `insert`, `merge`, and `delMin` -/

/-- With `[LinearOrder α]`, for every `x : α` and `ho : Heap α`,
`(Tinsert x ho : ℝ) + phiHeap (insert x ho) - phiHeap ho ≤
Real.logb 2 ((szHeap ho : ℝ) + 1)`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `A_insert`.) -/
theorem A_insert [LinearOrder α] (x : α) (ho : Heap α) :
    (Tinsert x ho : ℝ) + phiHeap (insert x ho) - phiHeap ho ≤
      Real.logb 2 ((szHeap ho : ℝ) + 1) := by
  rw [show Tinsert x ho = 0 from rfl, Nat.cast_zero, zero_add]
  exact deltaPhi_insert x ho

/-- With `[LinearOrder α]`, for every `ho1 ho2 : Heap α`,
`(Tmerge ho1 ho2 : ℝ) + phiHeap (merge ho1 ho2) - phiHeap ho1 -
phiHeap ho2 ≤
2 * Real.logb 2 ((szHeap ho1 : ℝ) + (szHeap ho2 : ℝ) + 1)`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `A_merge`.) -/
theorem A_merge [LinearOrder α] (ho1 ho2 : Heap α) :
    (Tmerge ho1 ho2 : ℝ) + phiHeap (merge ho1 ho2) - phiHeap ho1 - phiHeap ho2 ≤
      2 * Real.logb 2 ((szHeap ho1 : ℝ) + (szHeap ho2 : ℝ) + 1) := by
  rw [show Tmerge ho1 ho2 = 0 from rfl, Nat.cast_zero, zero_add]
  have hnonneg := Tree.logb_nonneg (a := (szHeap ho1 : ℝ) + szHeap ho2 + 1)
    (le_add_of_nonneg_left (by positivity))
  rcases ho1 with _ | h1
  · rw [merge_none_left, phiHeap_none]
    linarith
  rcases ho2 with _ | h2
  · rw [merge_none_right, phiHeap_none]
    linarith
  have hmono := Tree.logb_mono (a := (szHp h1 : ℝ) + szHp h2) (b := (szHp h1 : ℝ) + szHp h2 + 1)
    (by have := szHp_pos h1; positivity) (by linarith)
  have hlink := deltaPhi_link h1 h2
  simp only [merge_some_some, phiHeap_some, szHeap_some]
  linarith

/-- With `[LinearOrder α]`, for every `ho : Heap α`,
`(TdelMin ho : ℝ) + phiHeap (delMin ho) - phiHeap ho ≤
2 * Real.logb 2 ((szHeap ho : ℝ) + 1) + 4`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `A_del_min`.) -/
theorem A_delMin [LinearOrder α] (ho : Heap α) :
    (TdelMin ho : ℝ) + phiHeap (delMin ho) - phiHeap ho ≤
      2 * Real.logb 2 ((szHeap ho : ℝ) + 1) + 4 := by
  rcases ho with _ | ⟨x, hs⟩
  · simp [TdelMin]
  · have hT : (Tpass2 (pass1 hs) + Tpass1 hs : ℝ) = hs.length + 2 := by
      exact_mod_cast Tpass2_pass1_add_Tpass1 hs
    have hphi := deltaPhi_delMin (.mk x hs)
    have hmono := Tree.logb_mono (a := (szList hs : ℝ) + 1) (b := (szList hs : ℝ) + 1 + 1)
      (by positivity) (by linarith)
    rw [hps_mk] at hphi
    rw [TdelMin, szHeap_some, szHp_eq]
    push_cast
    linarith

/-! ### Operation histories -/

/-- With `[LinearOrder α]`, total execution of an `Op α` on a list of
`Heap α` argument states, defined by `execOp .Empty [] = none`,
`execOp (.Insert x) [ho] = insert x ho`,
`execOp .DelMin [ho] = delMin ho`, and
`execOp .Merge [ho1, ho2] = merge ho1 ho2`. Every other
operation/argument-list pair, including `.Empty` on a nonempty list,
`.Insert x` or `.DelMin` on a list of length other than `1`, and
`.Merge` on a list of length other than `2`, gives `none`.
(The specified operation cases are `exec` in
`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`; the fallback is part of this total Lean
definition.) -/
def execOp [LinearOrder α] : Op α → List (Heap α) → Heap α
  | .Empty, [] => none
  | .Insert x, [ho] => insert x ho
  | .DelMin, [ho] => delMin ho
  | .Merge, [ho1, ho2] => merge ho1 ho2
  | _, _ => none

/-- With `[LinearOrder α]`, the total natural-number cost of an
`Op α` on a list of `Heap α` argument states, defined by
`costOp .Empty ss = 0` for every `ss`,
`costOp (.Insert x) [ho] = Tinsert x ho`,
`costOp .DelMin [ho] = TdelMin ho`, and
`costOp .Merge [ho1, ho2] = Tmerge ho1 ho2`. Every other
operation/argument-list pair gives `0`.
(The specified operation cases are `cost` in
`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`; the fallback is part of this total Lean
definition.) -/
def costOp [LinearOrder α] : Op α → List (Heap α) → ℕ
  | .Empty, _ => 0
  | .Insert x, [ho] => Tinsert x ho
  | .DelMin, [ho] => TdelMin ho
  | .Merge, [ho1, ho2] => Tmerge ho1 ho2
  | _, _ => 0

theorem execOp_empty [LinearOrder α] : execOp (.Empty : Op α) [] = none := rfl

theorem execOp_insert [LinearOrder α] (x : α) (ho : Heap α) :
    execOp (.Insert x) [ho] = insert x ho := rfl

theorem execOp_delMin [LinearOrder α] (ho : Heap α) :
    execOp (.DelMin : Op α) [ho] = delMin ho := rfl

theorem execOp_merge [LinearOrder α] (ho1 ho2 : Heap α) :
    execOp (.Merge : Op α) [ho1, ho2] = merge ho1 ho2 := rfl

theorem costOp_empty [LinearOrder α] (ss : List (Heap α)) :
    costOp (.Empty : Op α) ss = 0 := rfl

theorem costOp_insert [LinearOrder α] (x : α) (ho : Heap α) :
    costOp (.Insert x) [ho] = Tinsert x ho := rfl

theorem costOp_delMin [LinearOrder α] (ho : Heap α) :
    costOp (.DelMin : Op α) [ho] = TdelMin ho := rfl

theorem costOp_merge [LinearOrder α] (ho1 ho2 : Heap α) :
    costOp (.Merge : Op α) [ho1, ho2] = Tmerge ho1 ho2 := rfl

/-- With `[LinearOrder α]`, the total real-valued per-operation bound
for an `Op α` on a list of `Heap α` argument states, defined by
`UOp .Empty ss = 0` for every `ss`,
`UOp (.Insert x) [ho] = Real.logb 2 ((szHeap ho : ℝ) + 1)` for every
`x`, `UOp .DelMin [ho] = 2 * Real.logb 2 ((szHeap ho : ℝ) + 1) + 4`,
and `UOp .Merge [ho1, ho2] =
2 * Real.logb 2 ((szHeap ho1 : ℝ) + (szHeap ho2 : ℝ) + 1)`.
Every other operation/argument-list pair gives `0`.
(The specified operation cases are `U` in
`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`; the fallback is part of this total Lean
definition.) -/
noncomputable def UOp [LinearOrder α] : Op α → List (Heap α) → ℝ
  | .Empty, _ => 0
  | .Insert _, [ho] => Real.logb 2 ((szHeap ho : ℝ) + 1)
  | .DelMin, [ho] => 2 * Real.logb 2 ((szHeap ho : ℝ) + 1) + 4
  | .Merge, [ho1, ho2] =>
    2 * Real.logb 2 ((szHeap ho1 : ℝ) + (szHeap ho2 : ℝ) + 1)
  | _, _ => 0

theorem UOp_empty [LinearOrder α] (ss : List (Heap α)) :
    UOp (.Empty : Op α) ss = 0 := rfl

theorem UOp_insert [LinearOrder α] (x : α) (ho : Heap α) :
    UOp (.Insert x) [ho] = Real.logb 2 ((szHeap ho : ℝ) + 1) := rfl

theorem UOp_delMin [LinearOrder α] (ho : Heap α) :
    UOp (.DelMin : Op α) [ho] = 2 * Real.logb 2 ((szHeap ho : ℝ) + 1) + 4 := rfl

theorem UOp_merge [LinearOrder α] (ho1 ho2 : Heap α) :
    UOp (.Merge : Op α) [ho1, ho2] =
      2 * Real.logb 2 ((szHeap ho1 : ℝ) + (szHeap ho2 : ℝ) + 1) := rfl

/-- With `[LinearOrder α]`, the conjunction of the following three
statements, in this order:
`∀ (f : Op α) (ss : List (Heap α)), (∀ s ∈ ss, True) →
ss.length = arityOp f → True`;
`∀ s : Heap α, True → 0 ≤ phiHeap s`; and
`∀ (f : Op α) (ss : List (Heap α)), (∀ s ∈ ss, True) →
ss.length = arityOp f → (costOp f ss : ℝ) + phiHeap (execOp f ss) -
(ss.map phiHeap).sum ≤ UOp f ss`.
(The obligations of the `Amortized` interpretation in
`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`; this explicit conjunction is the Lean
packaging.) -/
theorem amortized [LinearOrder α] :
    (∀ (f : Op α) (ss : List (Heap α)),
      (∀ s ∈ ss, True) → ss.length = arityOp f → True) ∧
    (∀ s : Heap α, True → 0 ≤ phiHeap s) ∧
    (∀ (f : Op α) (ss : List (Heap α)),
      (∀ s ∈ ss, True) → ss.length = arityOp f →
      (costOp f ss : ℝ) + phiHeap (execOp f ss) -
        (ss.map phiHeap).sum ≤ UOp f ss) := by
  refine ⟨fun _ _ _ _ => trivial, fun s _ => phiHeap_nonneg s, fun f ss _ hlen => ?_⟩
  rcases f with _ | x | _ | _ <;> rcases ss with _ | ⟨ho1, _ | ⟨ho2, _ | _⟩⟩ <;>
    simp [arityOp] at hlen
  · simp [costOp, execOp, UOp]
  · simpa [costOp, execOp, UOp] using A_insert x ho1
  · simpa [costOp, execOp, UOp] using A_delMin ho1
  · simpa [costOp, execOp, UOp, sub_sub] using A_merge ho1 ho2

/-- With `[LinearOrder α]`, the `AmortizedData (Op α) (Heap α)` value
whose data fields are `arity = arityOp`, `exec = execOp`,
`inv = fun _ => True`, `cost = costOp`, `Phi = phiHeap`, and
`U = UOp`. Its proof fields say that for every `f : Op α` and
`ss : List (Heap α)`, if `∀ s ∈ ss, True` and
`ss.length = arityOp f`, then the executed state satisfies `True` and
`(costOp f ss : ℝ) + phiHeap (execOp f ss) - (ss.map phiHeap).sum ≤
UOp f ss`; they also say that for every `s : Heap α`, `True` implies
`0 ≤ phiHeap s`.
(The `Amortized` interpretation in
`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, with the total fallback values in `execOp`,
`costOp`, and `UOp` as defined in this module.) -/
noncomputable def pairingAmortized [LinearOrder α] :
    AmortizedData (Op α) (Heap α) where
  arity := arityOp
  exec := execOp
  inv := fun _ => True
  cost := costOp
  Phi := phiHeap
  U := UOp
  inv_exec := by intro _ _ _ _; trivial
  ppos := by intro s _; exact phiHeap_nonneg s
  U_bound := by
    intro f ss h1 hlen
    exact amortized.2.2 f ss (fun s hs => h1 s hs) hlen

/-- With `[LinearOrder α]`, for `ot : RoseTree (Op α)` satisfying
`wf pairingAmortized ot`,
`cost_sum pairingAmortized ot ≤ U_sum pairingAmortized ot`.
Here `cost_sum` and `U_sum` sum the assigned `costOp` and `UOp`
values over the history `ot`.
(The shared framework theorem `t_sum_le_U_sum`, instantiated at
`pairingAmortized`.) -/
theorem pairing_t_sum_le_U_sum [LinearOrder α] (ot : RoseTree (Op α))
    (hwf : wf pairingAmortized ot) :
    cost_sum pairingAmortized ot ≤ U_sum pairingAmortized ot :=
  t_sum_le_U_sum pairingAmortized hwf

/-! ### Further size, potential, link, time, and lifting lemmas -/

/-- For every `h : Hp α` and `hs : List (Hp α)`,
`szList (h :: hs) = szHp h + szList hs` in `ℕ`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `sz_hps_Cons`.) -/
theorem szList_cons_hp (h : Hp α) (hs : List (Hp α)) :
    szList (h :: hs) = szHp h + szList hs := by
  obtain ⟨x, hsl⟩ := h
  rw [szList_cons, szHp_eq]
  omega

/-- For every `h : Hp α` and `hs : List (Hp α)`,
`phiList (h :: hs) = phiList (hps h) + phiList hs +
Real.logb 2 ((szList (hps h) : ℝ) + (szList hs : ℝ) + 1)`.
(Proved here as an active Lean theorem; `Φ_Cons` is commented out in
`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`.) -/
theorem phiList_cons_hp (h : Hp α) (hs : List (Hp α)) :
    phiList (h :: hs) = phiList (hps h) + phiList hs +
      Real.logb 2 ((szList (hps h) : ℝ) + (szList hs : ℝ) + 1) := by
  obtain ⟨x, hsl⟩ := h
  rw [phiList_cons, show hps (.mk x hsl) = hsl from rfl]

/-- With `[LinearOrder α]`, for every `x : α`, `lx : List (Hp α)`, and
`h : Hp α`,
`link (.mk x lx) h = match h with
| .mk y ly => if x < y then .mk x (.mk y ly :: lx)
  else .mk y (.mk x lx :: ly)`.
(Archive of Formal Proofs, `link2`.) -/
theorem link2 [LinearOrder α] (x : α) (lx : List (Hp α)) (h : Hp α) :
    link (.mk x lx) h = match h with
      | .mk y ly => if x < y then .mk x (.mk y ly :: lx) else .mk y (.mk x lx :: ly) := by
  obtain ⟨y, ly⟩ := h
  change link (.mk x lx) (.mk y ly) =
    if x < y then .mk x (.mk y ly :: lx) else .mk y (.mk x lx :: ly)
  by_cases hc : x < y
  · rw [link_eq_pos hc]; simp only [hc, ite_true]
  · rw [link_eq_neg hc]; simp only [hc, ite_false]

/-- For every `h1 h2 : Hp α`, `Tlink h1 h2 = 0` in `ℕ`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `T_link_0`.) -/
theorem Tlink_eq_zero (h1 h2 : Hp α) : Tlink h1 h2 = 0 := rfl

/-- For every `x : α` and `ho : Heap α`, `Tinsert x ho = 0` in `ℕ`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `T_insert_0`.) -/
theorem Tinsert_eq_zero (x : α) (ho : Heap α) : Tinsert x ho = 0 := rfl

/-- For every `ho1 ho2 : Heap α`, `Tmerge ho1 ho2 = 0` in `ℕ`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `T_merge_0`.) -/
theorem Tmerge_eq_zero (ho1 ho2 : Heap α) : Tmerge ho1 ho2 = 0 := rfl

/-- For `{β : Type v}`, `c : β`, and `f : Hp α → β`, the function
`liftHp c f : Heap α → β` defined by `liftHp c f none = c` and
`liftHp c f (some h) = f h` for every `h : Hp α`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `lift_hp`.) -/
def liftHp {β : Type v} (c : β) (f : Hp α → β) : Heap α → β
  | none => c
  | some h => f h

/-- For every `ho : Heap α`, `szHeap ho = liftHp 0 szHp ho`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, where `size_heap` is defined as
`lift_hp 0 sz`; here `szHeap` is defined by cases, so the declaration
is this proved equation.) -/
theorem szHeap_eq_liftHp (ho : Heap α) : szHeap ho = liftHp 0 szHp ho := by
  cases ho <;> rfl

/-- For every `ho : Heap α`, `phiHeap ho = liftHp 0 phiHp ho`.
(`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, where `Φ_heap` is defined as `lift_hp 0 Φ`;
here `phiHeap` is defined by cases, so the declaration is this proved
equation.) -/
theorem phiHeap_eq_liftHp (ho : Heap α) : phiHeap ho = liftHp 0 phiHp ho := by
  cases ho <;> rfl

end List2

end PairingHeap

end Cslib.Algorithms.Lean
