/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sublists
public import MathlibExt.Combinatorics.Enumerative.RascalWords

/-!
# Finite checks for ascent words

Ascents are counted among adjacent pairs, the ascent-sequence inequalities are checked over
letter positions, and avoidance of `001` and `210` is checked over three-letter subsequences.
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted

/-- **Counting ascents by adjacent pairs.** The ascent count is the number of strictly increasing
pairs in the zip of a word with its tail. -/
public theorem wordAscents_eq_countP_zip (w : List ℕ) :
    wordAscents w = (w.zip w.tail).countP (fun (a, b) => a < b) := by
  fun_induction wordAscents w with
  | case1 => rfl
  | case2 => rfl
  | case3 a b t ih =>
    change (if a < b then 1 else 0) + wordAscents (b :: t) = ((a, b) :: _).countP _
    rw [ih]
    by_cases hab : a < b
    · simp [hab, List.zip, Nat.add_comm]
    · simp [hab, List.zip]

/-- **Finite ascent-sequence check.** A word is an ascent sequence exactly when its first letter
(defaulting to zero for the empty word) is zero and the prefix ascent bound holds at every
position in its finite list of indices. -/
public theorem isAscentSeq_iff_all (w : List ℕ) :
    IsAscentSeq w ↔ w.headD 0 = 0 ∧ (List.finRange w.length).all (fun i =>
      decide (w[i.val] ≤ wordAscents (w.take i.val) + 1)) = true := by
  rw [List.all_eq_true]
  simp only [List.mem_finRange, forall_const, decide_eq_true_eq, IsAscentSeq]
  refine and_congr ?_ ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩
  cases w <;> simp

/-- **Finite check for avoiding 001 and 210.** A word avoids both patterns exactly when each
three-letter subsequence passes the check excluding an equal pair followed by a larger letter
and excluding a strictly decreasing triple. -/
public theorem avoids001210_iff_sublistsLen_all (w : List ℕ) :
    Avoids001210 w ↔ (w.sublistsLen 3).all (fun
      | [x, y, z] => decide (¬ (x = y ∧ y < z) ∧ ¬ (z < y ∧ y < x))
      | _ => true) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h t ht
    obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp ht
    match t with
    | [x, y, z] => exact decide_eq_true (h x y z hsub)
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen
  · intro h x y z hsub
    exact of_decide_eq_true (h [x, y, z] (List.mem_sublistsLen.mpr ⟨hsub, rfl⟩))

end MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted
