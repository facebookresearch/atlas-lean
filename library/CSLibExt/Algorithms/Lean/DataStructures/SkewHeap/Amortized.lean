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
    rw [lrh_node, size_node]
    rcases rh_cases l r with h | h
    · rw [h, pow_add, pow_one]
      have hlt : size l < size r := (rh_eq_one_iff l r).mp h
      have hih : (2 : ℕ) ^ lrh l ≤ size l + 1 := ihl
      calc 2 * (2 : ℕ) ^ lrh l ≤ 2 * (size l + 1) := Nat.mul_le_mul_left 2 hih
        _ ≤ size l + size r + 2 := by omega
    · rw [h]; simp; omega

/-- For every tree `t`, `(2 : ℕ) ^ rlh t ≤ size t + 1`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `Dexp`.) -/
theorem Dexp (t : Tree α) : (2 : ℕ) ^ rlh t ≤ size t + 1 := by
  induction t with
  | leaf => simp
  | node l a r _ ihr =>
    rw [rlh_node, size_node]
    rcases rh_cases l r with h | h
    · rw [h]; simp; omega
    · have hge : ¬ size l < size r := (rh_eq_zero_iff l r).mp h
      have heq : (1 - 0 + rlh r) = 1 + rlh r := by simp
      rw [h, heq, pow_add, pow_one]
      calc 2 * (2 : ℕ) ^ rlh r ≤ 2 * (size r + 1) := Nat.mul_le_mul_left 2 ihr
        _ ≤ size l + size r + 2 := by omega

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
  have h := Gexp (α := α) t
  have hcast : (2 : ℝ) ^ lrh t ≤ size1 t := by
    rw [size1_eq]
    have h' : ((2 ^ lrh t : ℕ) : ℝ) ≤ ((size t + 1 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'; exact h'
  have hlog : Real.logb 2 ((2 : ℝ) ^ lrh t) = (lrh t : ℝ) := by
    rw [Real.logb_pow]; simp
  rw [← hlog]
  exact (Real.logb_le_logb (by norm_num) (by positivity) (size1_pos t)).mpr hcast

/-- For every tree `t`, `(rlh t : ℝ) ≤ Real.logb 2 (size1 t)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `Dlog`; T. Nipkow (ed.), *Functional Data
Structures and Algorithms*, 2025, equation (22.1).) -/
theorem Dlog (t : Tree α) : (rlh t : ℝ) ≤ Real.logb 2 (size1 t) := by
  have h := Dexp (α := α) t
  have hcast : (2 : ℝ) ^ rlh t ≤ size1 t := by
    rw [size1_eq]
    have h' : ((2 ^ rlh t : ℕ) : ℝ) ≤ ((size t + 1 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'; exact h'
  have hlog : Real.logb 2 ((2 : ℝ) ^ rlh t) = (rlh t : ℝ) := by
    rw [Real.logb_pow]; simp
  rw [← hlog]
  exact (Real.logb_le_logb (by norm_num) (by positivity) (size1_pos t)).mpr hcast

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

theorem T_merge_node_node (l1 r1 l2 r2 : Tree α) (v1 v2 : α) :
    T_merge (.node l1 v1 r1) (.node l2 v2 r2) =
      (if v1 ≤ v2 then T_merge (.node l2 v2 r2) r1
       else T_merge (.node l1 v1 r1) r2) + 1 := by
  simp [T_merge]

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
  rw [rlh_node]
  have h : ((1 - rh l r + rlh r : ℕ) : ℤ) = ((1 - rh l r : ℕ) : ℤ) + (rlh r : ℤ) := by
    push_cast; ring
  rw [h]
  have h2 : ((1 - rh l r : ℕ) : ℤ) = 1 - (rh l r : ℤ) := by
    rw [Nat.cast_sub (rh_le_one l r)]; simp
  rw [h2]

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
  induction t1, t2 using merge.induct with
  | case1 t =>
    rw [merge_leaf_left]
    have hT : T_merge (Tree.leaf : Tree α) t = 1 := T_merge_leaf_left t
    rw [hT]; simp [rlh_leaf]; omega
  | case2 t ht =>
    rw [merge_leaf_right]
    have hT : T_merge t (Tree.leaf : Tree α) = 1 := T_merge_leaf_right t
    rw [hT]; simp [rlh_leaf]; omega
  | case3 l1 a1 r1 l2 a2 r2 h ih =>
    have e_merge : merge (.node l1 a1 r1) (.node l2 a2 r2) =
        .node (merge (.node l2 a2 r2) r1) a1 l1 := by simp [merge, h]
    have e_T : T_merge (.node l1 a1 r1) (.node l2 a2 r2) =
        T_merge (.node l2 a2 r2) r1 + 1 := by simp [T_merge, h]
    have hPhiMerge : Phi (merge (.node l1 a1 r1) (.node l2 a2 r2)) =
        Phi (merge (.node l2 a2 r2) r1) + Phi l1 +
          (rh (merge (.node l2 a2 r2) r1) l1 : ℤ) := by rw [e_merge, Phi_node]
    have hPhi1 : Phi (.node l1 a1 r1) = Phi l1 + Phi r1 + (rh l1 r1 : ℤ) :=
      Phi_node l1 a1 r1
    have hLrh : (lrh (merge (.node l1 a1 r1) (.node l2 a2 r2)) : ℤ) =
        (rh (merge (.node l2 a2 r2) r1) l1 : ℤ) +
          (lrh (merge (.node l2 a2 r2) r1) : ℤ) := by rw [e_merge, lrh_node_int]
    have hRlh1 : (rlh (.node l1 a1 r1) : ℤ) = (1 - (rh l1 r1 : ℤ)) + (rlh r1 : ℤ) :=
      rlh_node_int l1 a1 r1
    rw [hPhiMerge, hPhi1, hLrh, hRlh1, e_T]
    push_cast
    have hrh1 : (rh l1 r1 : ℤ) ≤ 1 := by exact_mod_cast rh_le_one l1 r1
    have hrhm : (rh (merge (.node l2 a2 r2) r1) l1 : ℤ) ≤ 1 := by
      exact_mod_cast rh_le_one _ _
    omega
  | case4 l1 a1 r1 l2 a2 r2 h ih =>
    have e_merge : merge (.node l1 a1 r1) (.node l2 a2 r2) =
        .node (merge (.node l1 a1 r1) r2) a2 l2 := by simp [merge, h]
    have e_T : T_merge (.node l1 a1 r1) (.node l2 a2 r2) =
        T_merge (.node l1 a1 r1) r2 + 1 := by simp [T_merge, h]
    have hPhiMerge : Phi (merge (.node l1 a1 r1) (.node l2 a2 r2)) =
        Phi (merge (.node l1 a1 r1) r2) + Phi l2 +
          (rh (merge (.node l1 a1 r1) r2) l2 : ℤ) := by rw [e_merge, Phi_node]
    have hPhi2 : Phi (.node l2 a2 r2) = Phi l2 + Phi r2 + (rh l2 r2 : ℤ) :=
      Phi_node l2 a2 r2
    have hLrh : (lrh (merge (.node l1 a1 r1) (.node l2 a2 r2)) : ℤ) =
        (rh (merge (.node l1 a1 r1) r2) l2 : ℤ) +
          (lrh (merge (.node l1 a1 r1) r2) : ℤ) := by rw [e_merge, lrh_node_int]
    have hRlh2 : (rlh (.node l2 a2 r2) : ℤ) = (1 - (rh l2 r2 : ℤ)) + (rlh r2 : ℤ) :=
      rlh_node_int l2 a2 r2
    rw [hPhiMerge, hPhi2, hLrh, hRlh2, e_T]
    push_cast
    have hrh2 : (rh l2 r2 : ℤ) ≤ 1 := by exact_mod_cast rh_le_one l2 r2
    have hrhm : (rh (merge (.node l1 a1 r1) r2) l2 : ℤ) ≤ 1 := by
      exact_mod_cast rh_le_one _ _
    omega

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
  have h1 : (T_merge t1 t2 : ℝ) + (Phi (merge t1 t2) : ℝ) - (Phi t1 : ℝ) -
        (Phi t2 : ℝ) ≤
      (lrh (merge t1 t2) : ℝ) + (rlh t1 : ℝ) + (rlh t2 : ℝ) + 1 := by
    exact_mod_cast amor_le t1 t2
  have hG : (lrh (merge t1 t2) : ℝ) ≤ Real.logb 2 (size1 (merge t1 t2)) := Glog _
  have hD1 : (rlh t1 : ℝ) ≤ Real.logb 2 (size1 t1) := Dlog _
  have hD2 : (rlh t2 : ℝ) ≤ Real.logb 2 (size1 t2) := Dlog _
  have hsize : size1 (merge t1 t2) = size1 t1 + size1 t2 - 1 := by
    rw [size1_eq, size1_eq, size1_eq, size_merge]; push_cast; ring
  have hpos1 : 0 < size1 (merge t1 t2) := size1_pos _
  have hpos2 : 0 < size1 t1 + size1 t2 := by
    have h1' := size1_pos t1; have h2' := size1_pos t2; linarith
  have hlog1 : Real.logb 2 (size1 (merge t1 t2)) ≤ Real.logb 2 (size1 t1 + size1 t2) := by
    apply (Real.logb_le_logb (by norm_num) hpos1 hpos2).mpr
    rw [hsize]; linarith [size1_pos t1, size1_pos t2]
  have hplus : Real.logb 2 (size1 t1) + Real.logb 2 (size1 t2) ≤
      2 * Real.logb 2 (size1 t1 + size1 t2) :=
    Real.plus_log_le_2log_plus (by norm_num) (size1_pos t1) (size1_pos t2)
  linarith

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
  have hPhi : Phi (.node .leaf a .leaf : Tree α) = 0 := by
    simp [Phi_node, Phi_leaf, rh]
  have hsize1 : size1 (.node .leaf a .leaf : Tree α) = 2 := by
    have hs : size (.node .leaf a .leaf : Tree α) = 1 := by simp [size_node, size_leaf]
    rw [size1_eq, hs]; norm_num
  have hins : insert a t = merge (.node .leaf a .leaf) t := rfl
  have hT : T_insert a t = T_merge (.node .leaf a .leaf) t := rfl
  rw [hPhi, hsize1] at h
  have h2 : (2 : ℝ) + size1 t = size1 t + 2 := by ring
  rw [h2] at h
  simp only [Int.cast_zero, sub_zero] at h
  rw [hins, hT]
  linarith

/-- For every tree `t` over a linearly ordered type, with no heap
hypothesis,
`(T_delMin t : ℝ) + (Phi (delMin t) : ℝ) - (Phi t : ℝ) ≤
3 * Real.logb 2 (size1 t + 2) + 1`. Here `delMin` is raw root
removal; the root is a minimum only under `heap t`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `a_del_min`.) -/
theorem a_delMin (t : Tree α) :
    (T_delMin t : ℝ) + (Phi (delMin t) : ℝ) - (Phi t : ℝ) ≤
      3 * Real.logb 2 (size1 t + 2) + 1 := by
  cases t with
  | leaf =>
    have hgoal : (T_delMin (Tree.leaf : Tree α) : ℝ) +
        (Phi (delMin (Tree.leaf : Tree α)) : ℝ) - (Phi (Tree.leaf : Tree α) : ℝ) = 0 := by
      simp [T_delMin, delMin, Phi_leaf]
    have hsize : size1 (Tree.leaf : Tree α) = 1 := by rw [size1_eq]; simp [size_leaf]
    rw [hgoal, hsize]
    have hlog : 0 ≤ Real.logb 2 ((1 : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by norm_num)
    linarith
  | node l a r =>
    have h := a_merge l r
    have hT : T_delMin (.node l a r) = T_merge l r := rfl
    have hD : delMin (.node l a r) = merge l r := rfl
    have hsize : size1 (.node l a r) = size1 l + size1 r := by
      simp only [size1, size1Nat_node, Nat.cast_add]
    have hPhi : Phi (.node l a r) = Phi l + Phi r + (rh l r : ℤ) := Phi_node l a r
    rw [hT, hD, hPhi, hsize]
    have hpos : 0 < size1 l + size1 r := by
      have h1' := size1_pos l; have h2' := size1_pos r; linarith
    have hlog : Real.logb 2 (size1 l + size1 r) ≤
        Real.logb 2 ((size1 l + size1 r) + 2) := by
      apply (Real.logb_le_logb (by norm_num) hpos (by linarith)).mpr; linarith
    have hrh : (0 : ℝ) ≤ ((rh l r : ℤ) : ℝ) := by
      exact_mod_cast Nat.zero_le (rh l r)
    push_cast
    linarith

/- ## Exercise 22.1 -/

/-- If `∀ x ∈ toSet t, a ≤ x`, then
`height (insert a t) = height t + 1`. No heap hypothesis is assumed. -/
theorem height_insert_min {a : α} {t : Tree α}
    (h : ∀ x ∈ toSet t, a ≤ x) : height (insert a t) = height t + 1 := by
  cases t with
  | leaf =>
    have e : insert a (Tree.leaf : Tree α) = .node .leaf a .leaf := by
      simp [insert, merge_leaf_right]
    rw [e]; simp
  | node l b r =>
    have hab : a ≤ b := h b (by simp [toSet_node])
    have e : insert a (.node l b r) = .node (.node l b r) a .leaf := by
      simp [insert, merge, hab, merge_leaf_right]
    rw [e]
    simp [height_node, height_leaf]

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
    have e : rangeTree m (k + 1) = insert m (rangeTree (m + 1) k) := rfl
    rw [e, toSet_insert] at hx
    rcases hx with hx | hx
    · simp at hx; omega
    · have := ih (m + 1) hx; omega

theorem height_rangeTree (m k : ℕ) : height (rangeTree m k) = k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    have e : rangeTree m (k + 1) = insert m (rangeTree (m + 1) k) := rfl
    rw [e, height_insert_min (t := rangeTree (m + 1) k) (a := m)]
    · rw [ih (m + 1)]
    · intro x hx
      have := toSet_rangeTree_ge (m + 1) k x hx; omega

theorem foldr_insert_range' (m k : ℕ) :
    List.foldr (fun a t => insert a t) .leaf (List.range' m k) = rangeTree m k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    have e : List.range' m (k + 1) = m :: List.range' (m + 1) k := rfl
    rw [e]
    simp only [List.foldr_cons]
    rw [ih (m + 1)]
    rfl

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
  cases t with
  | leaf =>
    change ((skewCost (.delMin : PQOp α) [Tree.leaf] : ℕ) : ℝ) +
        (Phi (skewExec (.delMin : PQOp α) [Tree.leaf]) : ℝ) -
          ((Phi (Tree.leaf : Tree α) : ℝ) + 0) = _
    rw [skewCost_delMin_leaf, skewExec_delMin]
    simp [delMin, Phi_leaf, T_delMin]
  | node l a r =>
    change ((skewCost (.delMin : PQOp α) [.node l a r] : ℕ) : ℝ) +
        (Phi (skewExec (.delMin : PQOp α) [.node l a r]) : ℝ) -
          ((Phi (.node l a r) : ℝ) + 0) = _
    rw [skewCost_delMin_node, skewExec_delMin, delMin_node]
    push_cast
    ring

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
