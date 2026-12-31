/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Amortized_Complexity/Skew_Heap_Analysis.thy` (Archive of Formal Proofs, entry `Amortized Complexity`, https://isa-afp.org/entries/Amortized_Complexity.html):
Copyright (c) 2014 Tobias Nipkow. All rights reserved.
Licensed under the BSD License.
Authors: Tobias Nipkow

`thys/Amortized_Complexity/Priority_Queue_ops_merge.thy` (Archive of Formal Proofs, entry `Amortized Complexity`, https://isa-afp.org/entries/Amortized_Complexity.html):
Copyright (c) 2014 Tobias Nipkow. All rights reserved.
Licensed under the BSD License.
Authors: Tobias Nipkow
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SkewHeap.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.Amortized.Framework
public import MathlibExt.Analysis.SpecialFunctions.Log.LogbInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Skew-heap amortized analysis

The potential-method analysis of skew-heap merge, insertion, and
root deletion. The potential counts right-heavy nodes, where a node
is right-heavy when its left subtree has fewer labelled nodes than
its right subtree. `T_merge` counts one for each recursive equation
or call of `merge`, including a leaf case; it is not wall-clock
runtime and does not price reuse of a persistent state. The main
local bound is `amor_le`, followed by logarithmic amortized bounds
for merge, insertion, and root deletion and an instantiation of the
rose-tree framework. History bounds assume a well-formed history.
There are also exact-length insertion witnesses showing that, for
every `k`, some `k` insertions produce height `k`.

References: T. Nipkow, "Amortized Complexity", Archive of Formal
Proofs (2014, BSD),
`thys/Amortized_Complexity/Skew_Heap_Analysis.thy` and
`thys/Amortized_Complexity/Priority_Queue_ops_merge.thy`
(https://isa-afp.org/entries/Amortized_Complexity.html);
T. Nipkow (ed.), *Functional Data Structures and Algorithms: A Proof
Assistant Approach*, ACM Books, 2025, §19.1, Chapter 22 (including
equation (22.1), Lemma 22.1, and Exercise 22.1), and Appendix B.10.
Names follow the terminology of the cited formalization where that
aids traceability.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace SkewHeap

open Cslib.Algorithms.Lean.Amortized


variable {α : Type u}


/- ## §22.2: potential, `rh`, `lrh`, `rlh` -/

/-- The right-heavy indicator of two subtrees:
`rh l r = if size l < size r then 1 else 0`, as a natural number.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`.) -/
def rh (l r : Tree α) : ℕ := if size l < size r then 1 else 0

theorem rh_cases (l r : Tree α) : rh l r = 1 ∨ rh l r = 0 := by unfold rh; split <;> simp

theorem rh_eq_one_iff (l r : Tree α) : rh l r = 1 ↔ size l < size r := by
  unfold rh; split <;> simp_all

theorem rh_eq_zero_iff (l r : Tree α) : rh l r = 0 ↔ ¬ size l < size r := by
  unfold rh; split <;> simp_all

/-- For all trees `l` and `r`, `rh l r ≤ 1`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `rh1`.) -/
theorem rh_le_one (l r : Tree α) : rh l r ≤ 1 := by unfold rh; split <;> omega

/-- The number of right-heavy nodes on the left spine, defined by
`lrh .leaf = 0` and `lrh (.node l a r) = rh l r + lrh l`, where
right-heavy means `size l < size r`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`.) -/
def lrh : Tree α → ℕ
  | .leaf => 0
  | .node l _ r => rh l r + lrh l

@[simp] theorem lrh_leaf : lrh (Tree.leaf : Tree α) = 0 := rfl
theorem lrh_node (l : Tree α) (a : α) (r : Tree α) : lrh (.node l a r) = rh l r + lrh l := rfl

/-- The number of nodes on the right spine that are not right-heavy,
defined by `rlh .leaf = 0` and
`rlh (.node l a r) = (1 - rh l r) + rlh r`, where right-heavy means
`size l < size r` and subtraction is in `ℕ`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`.) -/
def rlh : Tree α → ℕ
  | .leaf => 0
  | .node l _ r => (1 - rh l r) + rlh r

@[simp] theorem rlh_leaf : rlh (Tree.leaf : Tree α) = 0 := rfl
theorem rlh_node (l : Tree α) (a : α) (r : Tree α) :
    rlh (.node l a r) = (1 - rh l r) + rlh r := rfl

/-- For every tree `t`, `(2 : ℕ) ^ lrh t ≤ size t + 1`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `Gexp`.) -/
theorem Gexp (t : Tree α) : (2 : ℕ) ^ lrh t ≤ size t + 1 := by
  induction t with
  | leaf => simp
  | node l a r ihl _ =>
    rw [lrh_node, size_node, rh, pow_add]
    split <;> simp <;> omega

/-- For every tree `t`, `(2 : ℕ) ^ rlh t ≤ size t + 1`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `Dexp`.) -/
theorem Dexp (t : Tree α) : (2 : ℕ) ^ rlh t ≤ size t + 1 := by
  induction t with
  | leaf => simp
  | node l a r _ ihr =>
    rw [rlh_node, size_node, rh, pow_add]
    split <;> simp <;> omega

/-- The natural-number size convention defined recursively by
`size1Nat .leaf = 1` and
`size1Nat (.node l a r) = size1Nat l + size1Nat r`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
Chapter 4.) -/
def size1Nat : Tree α → ℕ
  | .leaf => 1
  | .node l _ r => size1Nat l + size1Nat r

@[simp] theorem size1Nat_leaf : size1Nat (Tree.leaf : Tree α) = 1 := rfl

theorem size1Nat_node (l : Tree α) (a : α) (r : Tree α) :
    size1Nat (.node l a r) = size1Nat l + size1Nat r := rfl

/-- For every tree `t`, `size1Nat t = size t + 1`. -/
theorem size1Nat_eq_size_add_one (t : Tree α) : size1Nat t = size t + 1 := by
  induction t with
  | leaf => rfl
  | node l a r ihl ihr =>
    rw [size1Nat_node, size_node, ihl, ihr]; omega

theorem size1Nat_merge [LinearOrder α] (t1 t2 : Tree α) :
    size1Nat (merge t1 t2) = size1Nat t1 + size1Nat t2 - 1 := by
  rw [size1Nat_eq_size_add_one, size1Nat_eq_size_add_one,
    size1Nat_eq_size_add_one, size_merge]; omega

/-- The real cast of `size1Nat`: `size1 t = (size1Nat t : ℝ)`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
Chapter 4.) -/
def size1 (t : Tree α) : ℝ := (size1Nat t : ℝ)

theorem size1_cast (t : Tree α) : size1 t = ((size1Nat t : ℕ) : ℝ) := rfl

theorem size1_eq (t : Tree α) : size1 t = (size t : ℝ) + 1 := by
  simp only [size1, size1Nat_eq_size_add_one, Nat.cast_add, Nat.cast_one]

/-- For all trees `t1` and `t2`,
`size1 t1 + size1 t2 = ((size1Nat t1 + size1Nat t2 : ℕ) : ℝ)`. -/
theorem size1_add_cast (t1 t2 : Tree α) :
    size1 t1 + size1 t2 = ((size1Nat t1 + size1Nat t2 : ℕ) : ℝ) := by
  simp only [size1, Nat.cast_add]

theorem size1_pos (t : Tree α) : 0 < size1 t := by rw [size1_eq]; positivity

/-- For every tree `t`, `(lrh t : ℝ) ≤ Real.logb 2 (size1 t)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `Glog`; T. Nipkow (ed.), *Functional Data
Structures and Algorithms*, 2025, equation (22.1).) -/
theorem Glog (t : Tree α) : (lrh t : ℝ) ≤ Real.logb 2 (size1 t) := by
  rw [Real.le_logb_iff_rpow_le one_lt_two (size1_pos t), Real.rpow_natCast, size1_eq]
  exact_mod_cast Gexp t

/-- For every tree `t`, `(rlh t : ℝ) ≤ Real.logb 2 (size1 t)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `Dlog`; T. Nipkow (ed.), *Functional Data
Structures and Algorithms*, 2025, equation (22.1).) -/
theorem Dlog (t : Tree α) : (rlh t : ℝ) ≤ Real.logb 2 (size1 t) := by
  rw [Real.le_logb_iff_rpow_le one_lt_two (size1_pos t), Real.rpow_natCast, size1_eq]
  exact_mod_cast Dexp t

variable {α : Type u} [LinearOrder α]

/- ## Time function and potential -/

/-- The recursive-equation count of skew `merge`, as a natural
number. If either input is `leaf`, the count is `1`. For nodes, it is
`(if a1 ≤ a2 then T_merge (.node l2 a2 r2) r1 else
T_merge (.node l1 a1 r1) r2) + 1`. Thus it counts one per recursive
equation or call, including the leaf case, following `merge`'s
branches; it is not wall-clock runtime and does not price reuse of a
persistent state. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`; T. Nipkow (ed.), *Functional Data
Structures and Algorithms*, 2025, Appendix B.10.) -/
def T_merge : Tree α → Tree α → ℕ
  | .leaf, _ => 1
  | _, .leaf => 1
  | .node l1 a1 r1, .node l2 a2 r2 =>
      (if a1 ≤ a2 then T_merge (.node l2 a2 r2) r1 else T_merge (.node l1 a1 r1) r2) + 1
termination_by t1 t2 => size t1 + size t2
decreasing_by (all_goals simp only [size_node]; omega)

theorem T_merge_leaf_left (t : Tree α) : T_merge .leaf t = 1 := by simp [T_merge]

theorem T_merge_leaf_right (t : Tree α) : T_merge t .leaf = 1 := by
  cases t with
  | leaf => simp [T_merge]
  | node l a r => simp [T_merge]

/-- The skew-heap potential, as an integer: `Phi .leaf = 0` and
`Phi (.node l a r) = Phi l + Phi r + (rh l r : ℤ)`, the number of
nodes whose left subtree has fewer labelled nodes than their right
subtree. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`.) -/
def Phi : Tree α → ℤ
  | .leaf => 0
  | .node l _ r => Phi l + Phi r + (rh l r : ℤ)

omit [LinearOrder α] in
@[simp] theorem Phi_leaf : Phi (Tree.leaf : Tree α) = 0 := rfl
omit [LinearOrder α] in
theorem Phi_node (l : Tree α) (a : α) (r : Tree α) :
    Phi (.node l a r) = Phi l + Phi r + (rh l r : ℤ) := rfl

omit [LinearOrder α] in
/-- For every tree `t`, `0 ≤ Phi t`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `Phi_nneg`.) -/
theorem Phi_nneg (t : Tree α) : 0 ≤ Phi t := by
  induction t with
  | leaf => simp
  | node l a r ihl _ => rw [Phi_node]; positivity

/-- There is a tree `t` over `ℕ` such that `Phi t ≠ 0`. -/
theorem exists_phi_pos : ∃ t : Tree ℕ, Phi t ≠ 0 := by
  refine ⟨.node .leaf 0 (.node .leaf 0 .leaf), ?_⟩
  simp [Phi, rh, size]

omit [LinearOrder α] in
theorem lrh_node_int (l : Tree α) (a : α) (r : Tree α) :
    (lrh (.node l a r) : ℤ) = (rh l r : ℤ) + (lrh l : ℤ) := by
  rw [lrh_node]; push_cast; ring

omit [LinearOrder α] in
theorem rlh_node_int (l : Tree α) (a : α) (r : Tree α) :
    (rlh (.node l a r) : ℤ) = (1 - (rh l r : ℤ)) + (rlh r : ℤ) := by
  rw [rlh_node, Nat.cast_add, Nat.cast_sub (rh_le_one l r), Nat.cast_one]

/-- For all trees `t1` and `t2` over a linearly ordered type, with no
heap hypothesis,
`(T_merge t1 t2 : ℤ) + Phi (merge t1 t2) - Phi t1 - Phi t2 ≤
(lrh (merge t1 t2) : ℤ) + (rlh t1 : ℤ) + (rlh t2 : ℤ) + 1`.
Here `T_merge` is the recursive-equation count of `merge`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `amor_le`; T. Nipkow (ed.), *Functional
Data Structures and Algorithms*, 2025, Lemma 22.1.) -/
theorem amor_le (t1 t2 : Tree α) :
    (T_merge t1 t2 : ℤ) + Phi (merge t1 t2) - Phi t1 - Phi t2 ≤
      (lrh (merge t1 t2) : ℤ) + (rlh t1 : ℤ) + (rlh t2 : ℤ) + 1 := by
  induction t1, t2 using merge.induct <;>
    grind only [merge, T_merge, Phi, lrh_node_int, rlh_node_int]

/-- For all trees `t1` and `t2` over a linearly ordered type, with no
heap or worst-case-height hypothesis,
`(T_merge t1 t2 : ℝ) + (Phi (merge t1 t2) : ℝ) - (Phi t1 : ℝ) -
(Phi t2 : ℝ) ≤ 3 * Real.logb 2 (size1 t1 + size1 t2) + 1`.
Here `T_merge` is the recursive-equation count of `merge`, not
wall-clock runtime or a persistent-reuse cost.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `a_merge`.) -/
theorem a_merge (t1 t2 : Tree α) :
    (T_merge t1 t2 : ℝ) + (Phi (merge t1 t2) : ℝ) - (Phi t1 : ℝ) - (Phi t2 : ℝ) ≤
      3 * Real.logb 2 (size1 t1 + size1 t2) + 1 := by
  have hcost : (T_merge t1 t2 : ℝ) + Phi (merge t1 t2) - Phi t1 - Phi t2 ≤
      (lrh (merge t1 t2) : ℝ) + rlh t1 + rlh t2 + 1 := mod_cast amor_le t1 t2
  have hlog : Real.logb 2 (size1 (merge t1 t2)) ≤ Real.logb 2 (size1 t1 + size1 t2) :=
    Real.logb_le_logb_of_le one_lt_two (size1_pos _) (by simp [size1_eq, size_merge]; linarith)
  linarith [Glog (merge t1 t2), Dlog t1, Dlog t2,
    Real.plus_log_le_2log_plus one_lt_two (size1_pos t1) (size1_pos t2)]

/-- The natural-number recursive-equation count assigned to insertion,
with the singleton first:
`T_insert a t = T_merge (.node .leaf a .leaf) t`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`; T. Nipkow (ed.), *Functional Data
Structures and Algorithms*, 2025, Appendix B.10.) -/
def T_insert (a : α) (t : Tree α) : ℕ := T_merge (.node .leaf a .leaf) t

/-- The natural-number count assigned to root deletion:
`T_delMin .leaf = 0` and `T_delMin (.node l a r) = T_merge l r`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`; T. Nipkow (ed.), *Functional Data
Structures and Algorithms*, 2025, Appendix B.10.) -/
def T_delMin : Tree α → ℕ
  | .leaf => 0
  | .node l _ r => T_merge l r

/-- For every label `a` and tree `t` over a linearly ordered type,
with no heap hypothesis,
`(T_insert a t : ℝ) + (Phi (insert a t) : ℝ) - (Phi t : ℝ) ≤
3 * Real.logb 2 (size1 t + 2) + 1`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `a_insert`.) -/
theorem a_insert (a : α) (t : Tree α) :
    (T_insert a t : ℝ) + (Phi (insert a t) : ℝ) - (Phi t : ℝ) ≤
      3 * Real.logb 2 (size1 t + 2) + 1 := by
  have h := a_merge (.node .leaf a .leaf : Tree α) t
  rw [show Phi (.node .leaf a .leaf : Tree α) = 0 by simp [Phi_node, rh],
    show size1 (.node .leaf a .leaf : Tree α) = 2 by norm_num [size1_eq], add_comm 2] at h
  simpa only [Int.cast_zero, sub_zero] using! h

/-- For every tree `t` over a linearly ordered type, with no heap
hypothesis,
`(T_delMin t : ℝ) + (Phi (delMin t) : ℝ) - (Phi t : ℝ) ≤
3 * Real.logb 2 (size1 t + 2) + 1`. Here `delMin` is raw root
removal; the root is a minimum under `heap t`, but not in general.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `a_del_min`.) -/
theorem a_delMin (t : Tree α) :
    (T_delMin t : ℝ) + (Phi (delMin t) : ℝ) - (Phi t : ℝ) ≤
      3 * Real.logb 2 (size1 t + 2) + 1 := by
  cases t with
  | leaf =>
    have hlog := Real.logb_nonneg one_lt_two (by norm_num : (1 : ℝ) ≤ 1 + 2)
    simp [T_delMin, delMin, size1]
    linarith
  | node l a r =>
    have h := a_merge l r
    have hlog : Real.logb 2 (size1 l + size1 r) ≤ Real.logb 2 (size1 (.node l a r) + 2) :=
      Real.logb_le_logb_of_le one_lt_two (add_pos (size1_pos l) (size1_pos r))
        (by simp [size1_eq]; linarith)
    have hrh : (0 : ℝ) ≤ rh l r := Nat.cast_nonneg _
    simp only [T_delMin, delMin_node, Phi_node]
    push_cast
    linarith

/- ## Exercise 22.1 -/

/-- If `∀ x ∈ toSet t, a ≤ x`, then
`height (insert a t) = height t + 1`. No heap hypothesis is assumed. -/
theorem height_insert_min {a : α} {t : Tree α}
    (h : ∀ x ∈ toSet t, a ≤ x) : height (insert a t) = height t + 1 := by
  cases t with
  | leaf => simp [insert, merge_leaf_right]
  | node l b r => simp [insert, merge, h b (by simp), merge_leaf_right]

/-- A recursively defined tree over `ℕ`: `rangeTree m 0 = .leaf` and
`rangeTree m (k + 1) = insert m (rangeTree (m + 1) k)`. For positive
`k`, this inserts `m + k - 1`, then the preceding values down to `m`,
in that temporal order. -/
def rangeTree : ℕ → ℕ → Tree ℕ
  | _, 0 => .leaf
  | m, k + 1 => insert m (rangeTree (m + 1) k)

theorem toSet_rangeTree_ge (m k : ℕ) (x : ℕ) (hx : x ∈ toSet (rangeTree m k)) :
    m ≤ x := by
  induction k generalizing m with
  | zero => simp [rangeTree] at hx
  | succ k ih =>
    rcases (toSet_insert ..).subset hx with hx | hx
    · exact hx.ge
    · exact Nat.le_of_succ_le (ih (m + 1) hx)

theorem height_rangeTree (m k : ℕ) : height (rangeTree m k) = k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [rangeTree, height_insert_min, ih]
    exact fun x hx => Nat.le_of_succ_le (toSet_rangeTree_ge _ _ x hx)

theorem foldr_insert_range' (m k : ℕ) :
    List.foldr (fun a t => insert a t) .leaf (List.range' m k) = rangeTree m k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [List.range'_succ, ih, rangeTree]

/-- For every natural number `k`, there is a list `ns` of `k` natural
numbers such that inserting its elements into the empty skew heap,
rightmost first by `List.foldr`, gives a tree of height `k`:
`ns.length = k ∧
height (List.foldr (fun a t => insert a t) .leaf ns) = k`.
For example, `ns` may be `[0, 1, …, k - 1]`, empty when `k = 0`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
Exercise 22.1.) -/
theorem exercise_22_1_foldr (k : ℕ) :
    ∃ ns : List ℕ,
      ns.length = k ∧
        height (List.foldr (fun a t => insert a t) .leaf ns) = k := by
  refine ⟨List.range' 0 k, ?_, ?_⟩
  · simp
  · rw [foldr_insert_range', height_rangeTree]

/-- For every natural number `k`, there is a list `ns` of `k` natural
numbers such that inserting its elements into the empty skew heap one
by one, first element first by `List.foldl`, gives a tree of height
`k`: `ns.length = k ∧
height (List.foldl (fun t a => insert a t) .leaf ns) = k`.
For example, `ns` may be the decreasing list `[k - 1, …, 1, 0]`,
empty when `k = 0`, in which each insertion is a new minimum.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
Exercise 22.1.) -/
theorem exercise_22_1 (k : ℕ) :
    ∃ ns : List ℕ,
      ns.length = k ∧
        height (List.foldl (fun t a => insert a t) .leaf ns) = k := by
  obtain ⟨ns, hlen, hns⟩ := exercise_22_1_foldr k
  exact ⟨ns.reverse, by rw [List.length_reverse, hlen],
    by rw [List.foldl_reverse, hns]⟩

/- ## Instantiation of the framework for skew heaps -/

/-- Skew-heap history operations over `α`: `empty`, `insert a` for a
label `a`, `delMin`, and `merge`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Priority_Queue_ops_merge.thy`.) -/
inductive PQOp (α : Type u) where
  | empty : PQOp α
  | insert : α → PQOp α
  | delMin : PQOp α
  | merge : PQOp α

/-- The arity of a skew-heap history operation: `empty` has arity `0`,
`insert a` and `delMin` have arity `1`, and `merge` has arity `2`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Priority_Queue_ops_merge.thy`.) -/
def pqArity : PQOp α → ℕ
  | .empty => 0
  | .insert _ => 1
  | .delMin => 1
  | .merge => 2

/-- Totalized execution of a skew-heap history operation.
`skewExec .empty ss = .leaf` for every argument list `ss`;
`skewExec (.insert a) [t] = insert a t`;
`skewExec .delMin [t] = delMin t`; and
`skewExec .merge [t1, t2] = merge t1 t2`. Every other
operation/argument-list pair returns `.leaf`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, with the arity-mismatched cases totalized
as stated.) -/
def skewExec : PQOp α → List (Tree α) → Tree α
  | .empty, _ => .leaf
  | .insert a, [t] => insert a t
  | .delMin, [t] => delMin t
  | .merge, [t1, t2] => merge t1 t2
  | _, _ => .leaf

/-- The totalized natural-number cost of a skew-heap history
operation. `skewCost .empty ss = 1` for every argument list `ss`;
`skewCost (.insert a) [t] = T_merge (.node .leaf a .leaf) t + 1`;
`skewCost .delMin [t] = T_delMin t + 1`; and
`skewCost .merge [t1, t2] = T_merge t1 t2`. Every other
operation/argument-list pair has cost `0`. These are
recursive-equation counts with the stated added constants, not
wall-clock runtime. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, with the arity-mismatched cases totalized
as stated.) -/
def skewCost : PQOp α → List (Tree α) → ℕ
  | .empty, _ => 1
  | .insert a, [t] => T_merge (.node .leaf a .leaf) t + 1
  | .delMin, [t] => T_delMin t + 1
  | .merge, [t1, t2] => T_merge t1 t2
  | _, _ => 0

/-- The totalized real-valued bound for a skew-heap history operation.
`skewU .empty ss = 1` for every argument list `ss`; insertion and
root deletion on `[t]` both get `3 * Real.logb 2 (size1 t + 2) + 2`;
merge on `[t1, t2]` gets
`3 * Real.logb 2 (size1 t1 + size1 t2) + 1`. Every other
operation/argument-list pair gets `0`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, with the arity-mismatched cases totalized
as stated.) -/
noncomputable def skewU : PQOp α → List (Tree α) → ℝ
  | .empty, _ => 1
  | .insert _, [t] => 3 * Real.logb 2 (size1 t + 2) + 2
  | .delMin, [t] => 3 * Real.logb 2 (size1 t + 2) + 2
  | .merge, [t1, t2] => 3 * Real.logb 2 (size1 t1 + size1 t2) + 1
  | _, _ => 0

theorem skewExec_empty : skewExec (PQOp.empty : PQOp α) [] = .leaf := by simp [skewExec]

theorem skewExec_insert (a : α) (t : Tree α) :
    skewExec (.insert a) [t] = insert a t := by simp [skewExec]

theorem skewExec_delMin (t : Tree α) : skewExec .delMin [t] = delMin t := by simp [skewExec]

theorem skewExec_merge (t1 t2 : Tree α) :
    skewExec .merge [t1, t2] = merge t1 t2 := by simp [skewExec]

theorem skewCost_empty : skewCost (PQOp.empty : PQOp α) [] = 1 := by simp [skewCost]

theorem skewCost_insert (a : α) (t : Tree α) :
    skewCost (.insert a) [t] = T_merge (.node .leaf a .leaf) t + 1 := by simp [skewCost]

theorem skewCost_delMin_leaf :
    skewCost (PQOp.delMin : PQOp α) [Tree.leaf] = 1 := by
  simp [skewCost, T_delMin]

theorem skewCost_delMin_node (l : Tree α) (a : α) (r : Tree α) :
    skewCost .delMin [.node l a r] = T_delMin (.node l a r) + 1 := by
  simp [skewCost]

theorem skewCost_merge (t1 t2 : Tree α) :
    skewCost .merge [t1, t2] = T_merge t1 t2 := by simp [skewCost]

omit [LinearOrder α] in
theorem skewU_empty : skewU (PQOp.empty : PQOp α) [] = 1 := by simp [skewU]

omit [LinearOrder α] in
theorem skewU_insert (a : α) (t : Tree α) :
    skewU (.insert a) [t] = 3 * Real.logb 2 (size1 t + 2) + 2 := by simp [skewU]

omit [LinearOrder α] in
theorem skewU_delMin (t : Tree α) :
    skewU .delMin [t] = 3 * Real.logb 2 (size1 t + 2) + 2 := by simp [skewU]

omit [LinearOrder α] in
theorem skewU_merge (t1 t2 : Tree α) :
    skewU .merge [t1, t2] = 3 * Real.logb 2 (size1 t1 + size1 t2) + 1 := by simp [skewU]

/-- The rose-tree amortized structure for skew heaps over a linearly
ordered type. Its operations are `PQOp α` with arity `pqArity`
(`empty` 0, insertion and root deletion 1, merge 2); execution,
cost, and bound are the totalized `skewExec`, `skewCost`, and `skewU`;
the invariant is `True` for every tree, not heap order; and the
potential is `fun t => (Phi t : ℝ)`. On arity-matching arguments the
costs are `1` for empty, `T_insert a t + 1` for insertion,
`T_delMin t + 1` for root deletion, and `T_merge t1 t2` for merge,
with the logarithmic bounds stated by `skewU`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`.) -/
noncomputable def skewAmortized : AmortizedData (PQOp α) (Tree α) where
  arity := pqArity
  exec := skewExec
  inv := fun _ => True
  cost := skewCost
  Phi := fun t => (Phi t : ℝ)
  U := skewU
  inv_exec := by intro f ss _ _; trivial
  ppos := by
    intro s _
    have h := Phi_nneg s
    exact_mod_cast h
  U_bound := by
    intro f ss _ hlen
    cases f with
    | empty =>
      cases ss with
      | nil =>
        rw [skewExec_empty, skewCost_empty, skewU_empty]
        simp [Phi_leaf]
      | cons s ss => simp [pqArity] at hlen
    | insert a =>
      cases ss with
      | nil => simp [pqArity] at hlen
      | cons t ss =>
        cases ss with
        | nil =>
          rw [skewExec_insert, skewCost_insert, skewU_insert]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have h := a_insert a t
          have hT : T_insert a t = T_merge (.node .leaf a .leaf) t := rfl
          have hins : insert a t = merge (.node .leaf a .leaf) t := rfl
          rw [hT] at h
          have hcost : ((T_merge (.node .leaf a .leaf) t + 1 : ℕ) : ℝ) =
              (T_merge (.node .leaf a .leaf) t : ℝ) + 1 := by push_cast; ring
          rw [hcost]
          linarith
        | cons _ _ => simp [pqArity] at hlen
    | delMin =>
      cases ss with
      | nil => simp [pqArity] at hlen
      | cons t ss =>
        cases ss with
        | nil =>
          rw [skewExec_delMin, skewU_delMin]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          cases t with
          | leaf =>
            rw [skewCost_delMin_leaf]
            simp [Phi_leaf, delMin, size1, size1Nat]
            have hlog : 0 ≤ Real.logb 2 ((1 : ℝ) + 2) :=
              Real.logb_nonneg (by norm_num) (by norm_num)
            linarith
          | node l a r =>
            rw [skewCost_delMin_node]
            have h := a_delMin (.node l a r)
            have hcost : ((T_delMin (.node l a r) + 1 : ℕ) : ℝ) =
                (T_delMin (.node l a r) : ℝ) + 1 := by push_cast; ring
            rw [hcost]
            linarith
        | cons _ _ => simp [pqArity] at hlen
    | merge =>
      cases ss with
      | nil => simp [pqArity] at hlen
      | cons t1 ss =>
        cases ss with
        | nil => simp [pqArity] at hlen
        | cons t2 ss =>
          cases ss with
          | nil =>
            rw [skewExec_merge, skewCost_merge, skewU_merge]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have h := a_merge t1 t2
            linarith
          | cons _ _ => simp [pqArity] at hlen

/-- For every well-formed skew-heap operation history `ot`,
`cost_sum skewAmortized ot ≤ U_sum skewAmortized ot`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy` and `Amortized_Framework.thy`.) -/
theorem skew_t_sum_le_U_sum {ot : RoseTree (PQOp α)} (hw : wf skewAmortized ot) :
    cost_sum skewAmortized ot ≤ U_sum skewAmortized ot :=
  t_sum_le_U_sum skewAmortized hw

/- ## The potential method (book Ch. 19, §19.1) -/

/-- For all trees `t1` and `t2` over a linearly ordered type,
`acost skewAmortized (.merge : PQOp α) [t1, t2] =
(T_merge t1 t2 : ℝ) + (Phi (merge t1 t2) : ℝ) -
((Phi t1 : ℝ) + (Phi t2 : ℝ))`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§19.1, equation (19.1) for a two-argument operation.) -/
theorem amortizedCost_merge (t1 t2 : Tree α) :
    acost skewAmortized (.merge : PQOp α) [t1, t2] =
      (T_merge t1 t2 : ℝ) + (Phi (merge t1 t2) : ℝ) -
        ((Phi t1 : ℝ) + (Phi t2 : ℝ)) := by
  change ((skewCost (.merge : PQOp α) [t1, t2] : ℕ) : ℝ) +
      (Phi (skewExec (.merge : PQOp α) [t1, t2]) : ℝ) -
        ((Phi t1 : ℝ) + ((Phi t2 : ℝ) + 0)) = _
  rw [skewCost_merge, skewExec_merge]
  ring

theorem amortizedCost_insert (a : α) (t : Tree α) :
    acost skewAmortized (.insert a) [t] =
      ((T_insert a t : ℝ) + 1) + (Phi (insert a t) : ℝ) - (Phi t : ℝ) := by
  change ((skewCost (.insert a) [t] : ℕ) : ℝ) +
      (Phi (skewExec (.insert a) [t]) : ℝ) - ((Phi t : ℝ) + 0) = _
  rw [skewCost_insert, skewExec_insert]
  have hT : T_insert a t = T_merge (.node .leaf a .leaf) t := rfl
  rw [hT]
  push_cast
  ring

theorem amortizedCost_delMin (t : Tree α) :
    acost skewAmortized (.delMin : PQOp α) [t] =
      ((T_delMin t : ℝ) + 1) + (Phi (delMin t) : ℝ) - (Phi t : ℝ) := by
  change ((skewCost (.delMin : PQOp α) [t] : ℕ) : ℝ) +
      (Phi (skewExec (.delMin : PQOp α) [t]) : ℝ) - ((Phi t : ℝ) + 0) = _
  simp [skewCost, skewExec]

/-- For every well-formed skew-heap operation history `ot`,
`cost_sum skewAmortized ot =
acost_sum skewAmortized ot - (Phi (state skewAmortized ot) : ℝ)`.
This is the rose-tree history form of the potential method's
telescoping identity; it is not a statement about arbitrary
persistent reuse of a state.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§19.1; T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`.) -/
theorem potential_method_telescoping {ot : RoseTree (PQOp α)}
    (hw : wf skewAmortized ot) :
    cost_sum skewAmortized ot =
      acost_sum skewAmortized ot - (Phi (state skewAmortized ot) : ℝ) :=
  t_sum_a_sum skewAmortized hw

/-- For every well-formed skew-heap operation history `ot`,
`cost_sum skewAmortized ot ≤ acost_sum skewAmortized ot`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§19.1; T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`.) -/
theorem potential_method_le {ot : RoseTree (PQOp α)}
    (hw : wf skewAmortized ot) :
    cost_sum skewAmortized ot ≤ acost_sum skewAmortized ot :=
  t_sum_le_a_sum skewAmortized hw


end SkewHeap

end Cslib.Algorithms.Lean
