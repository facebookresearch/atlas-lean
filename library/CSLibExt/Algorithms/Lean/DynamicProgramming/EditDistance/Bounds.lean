/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Metric
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.WLOG

/-!
# Length, concatenation and window bounds for edit distance

Elementary bounds for the unit-cost edit distance `d x y = (editDistance x y).ret.distance` of
`EditDistance.Algorithm`, used by Ganguly, Mossel and Rácz for words with overlap in their
analysis of sequence assembly from corrupted shotgun reads. Windows of a list are the factors
`x.extract i (i + m) = (x.drop i).take m` of core Lean.

## Main results

* `length_le_length_add_editDistance` and `editDistance_le_length_add_length`: the lengths of
  two lists differ by at most their distance, which is at most their total length.
* `editDistance_append_le`: subadditivity under concatenation, from
  `EditScript.Transforms.append` and `EditScript.cost_append`.
* `editDistance_dropLast_le`: deleting the last element of both lists does not increase the
  distance (inequality (3) of the source).
* `editDistance_take_le`: the same for prefixes of one length of two lists of equal length.
* `editDistance_extract_le`: two windows of length at most `m` of one list starting at `i` and `j`
  are at distance at most `2 |i - j|`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 4.3 (inequality (3)) and Appendix A (proofs of Lemmas 4.1
and 4.3).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean

universe u

variable {α : Type u} [BEq α] [LawfulBEq α]

/-- **Lengths differ by at most the edit distance.** For lists `x` and `y` over a type whose
Boolean equality test agrees with equality,
`y.length ≤ x.length + (editDistance x y).ret.distance`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (the remark `ed (X, ∅) = n`) and Appendix A (proof of
Lemma 4.1: on words of equal length, deletions and insertions are equally many). -/
theorem length_le_length_add_editDistance (x y : List α) :
    y.length ≤ x.length + (editDistance x y).ret.distance := by
  simpa only [editDistance_nil_left] using editDistance_triangle [] x y

/-- **The edit distance is at most the total length.** For lists `x` and `y` over a type whose
Boolean equality test agrees with equality,
`(editDistance x y).ret.distance ≤ x.length + y.length`: delete every element of `x`, then
insert every element of `y`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Appendix A (proof of Lemma 4.3: going from one word to another by
deletions followed by insertions). -/
theorem editDistance_le_length_add_length (x y : List α) :
    (editDistance x y).ret.distance ≤ x.length + y.length := by
  simpa only [editDistance_nil_left, editDistance_nil_right] using editDistance_triangle x [] y

/-- **Subadditivity of the edit distance.** For lists `x₁`, `x₂`, `y₁` and `y₂` over a type
whose Boolean equality test agrees with equality, the distance from `x₁ ++ x₂` to `y₁ ++ y₂` is
at most the distance from `x₁` to `y₁` plus the distance from `x₂` to `y₂`: the two returned
edit scripts, run one after the other, transform `x₁ ++ x₂` into `y₁ ++ y₂`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Appendix A (the first display of the proof of Lemma 4.1) and
Section 4.3 (subadditivity in the proof of Lemma 4.6). -/
theorem editDistance_append_le (x₁ x₂ y₁ y₂ : List α) :
    (editDistance (x₁ ++ x₂) (y₁ ++ y₂)).ret.distance ≤
      (editDistance x₁ y₁).ret.distance + (editDistance x₂ y₂).ret.distance := by
  have h := editDistance_minimal (x₁ ++ x₂) (y₁ ++ y₂) _
    ((editDistance_script_applies x₁ y₁).append (editDistance_script_applies x₂ y₂))
  rwa [EditScript.cost_append, editDistance_script_cost, editDistance_script_cost] at h

private theorem editDistance_cons_cons_le (a b : α) (x y : List α) :
    (editDistance (a :: x) (b :: y)).ret.distance ≤
      (editDistance [a] [b]).ret.distance + (editDistance x y).ret.distance := by
  simpa only [List.singleton_append] using editDistance_append_le [a] x [b] y

private theorem editDistance_singleton_le (a b : α) :
    (editDistance [a] [b]).ret.distance ≤ 1 :=
  le_of_le_of_eq (editDistance_minimal [a] [b] [.substitute a b]
    (by simp [EditScript.Transforms, EditScript.apply?])) rfl

private theorem editDistance_cons_left_le (a : α) (x y : List α) :
    (editDistance (a :: x) y).ret.distance ≤ (editDistance x y).ret.distance + 1 := by
  simpa only [List.singleton_append, List.nil_append, editDistance_nil_right,
    List.length_singleton, Nat.add_comm] using editDistance_append_le [a] x [] y

private theorem editDistance_cons_right_le (a : α) (x y : List α) :
    (editDistance x (a :: y)).ret.distance ≤ (editDistance x y).ret.distance + 1 := by
  rw [editDistance_comm, editDistance_comm x]
  exact editDistance_cons_left_le a y x

private theorem editDistance_dropLast_le_cost {script : EditScript α} {source target : List α}
    (h : script.Transforms source target) :
    (editDistance source.dropLast target.dropLast).ret.distance ≤ script.cost := by
  unfold EditScript.Transforms at h
  fun_induction EditScript.apply? script source generalizing target with
  | case6 _ _ _ x =>
    have hmin := editDistance_minimal _ _ _ h
    rcases x with _ | ⟨c, x⟩ <;>
      grind [editDistance_nil_left, editDistance_cons_left_le, EditScript.cost, EditStep.cost]
  | case9 =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    have hmin := editDistance_minimal _ _ _ hy
    rcases y with _ | ⟨c, y⟩ <;>
      grind [editDistance_nil_right, editDistance_cons_right_le, EditScript.cost, EditStep.cost]
  | case3 _ _ _ x | case10 _ _ _ _ x =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    have hmin := editDistance_minimal _ _ _ hy
    rcases x with _ | ⟨c, x⟩ <;> rcases y with _ | ⟨e, y⟩ <;>
      grind [editDistance_self, editDistance_nil_left, editDistance_nil_right,
        editDistance_cons_cons_le, editDistance_singleton_le, EditScript.cost, EditStep.cost]
  | _ => grind [editDistance_self]

/-- **Deleting the last elements does not increase the edit distance.** For lists `x` and `y`
over a type whose Boolean equality test agrees with equality, the distance from `x.dropLast` to
`y.dropLast` is at most the distance from `x` to `y`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 4.3, inequality (3). -/
theorem editDistance_dropLast_le (x y : List α) :
    (editDistance x.dropLast y.dropLast).ret.distance ≤ (editDistance x y).ret.distance := by
  have h := editDistance_dropLast_le_cost (editDistance_script_applies x y)
  rwa [editDistance_script_cost] at h

/-- **Prefixes of one length are at most as far apart.** For lists `x` and `y` of equal length
over a type whose Boolean equality test agrees with equality, and every natural number `j`, the
distance from `x.take j` to `y.take j` is at most the distance from `x` to `y`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 4.3, inequality (3), and Appendix A (its use in the proof of
Lemma 4.2). -/
theorem editDistance_take_le {x y : List α} (h : x.length = y.length) (j : ℕ) :
    (editDistance (x.take j) (y.take j)).ret.distance ≤ (editDistance x y).ret.distance := by
  induction hd : x.length - j generalizing x y with
  | zero =>
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  | succ d ih =>
    have hx : x.dropLast.length = y.dropLast.length := by simp [h]
    have hd' : x.dropLast.length - j = d := by simp only [List.length_dropLast]; omega
    have key := ih hx hd'
    have ex : x.dropLast.take j = x.take j := by
      rw [List.dropLast_eq_take, List.take_take]
      congr 1
      omega
    have ey : y.dropLast.take j = y.take j := by
      rw [List.dropLast_eq_take, List.take_take]
      congr 1
      omega
    rw [ex, ey] at key
    exact key.trans (editDistance_dropLast_le x y)

private theorem editDistance_append_append_le (u w v : List α) :
    (editDistance (u ++ w) (w ++ v)).ret.distance ≤ u.length + v.length := by
  have h₁ : (editDistance w (w ++ v)).ret.distance ≤ v.length := by
    have h := editDistance_append_le w [] w v
    rwa [List.append_nil, editDistance_self, editDistance_nil_left, Nat.zero_add] at h
  have h₂ := editDistance_append_le u w [] (w ++ v)
  rw [List.nil_append, editDistance_nil_right] at h₂
  omega

private theorem editDistance_take_drop_take_le (y : List α) (m k : ℕ) :
    (editDistance (y.take m) ((y.drop k).take m)).ret.distance ≤ 2 * k := by
  rcases le_or_gt k m with hkm | hkm
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have e₁ : y.take (k + r) = y.take k ++ (y.drop k).take r := List.take_add
    have e₂ : (y.drop k).take (k + r) =
        (y.drop k).take r ++ ((y.drop k).drop r).take k := by
      rw [Nat.add_comm, List.take_add]
    rw [e₁, e₂]
    calc _ ≤ (y.take k).length + (((y.drop k).drop r).take k).length :=
          editDistance_append_append_le _ _ _
      _ ≤ 2 * k := by simp only [List.length_take]; omega
  · calc _ ≤ (y.take m).length + ((y.drop k).take m).length :=
          editDistance_le_length_add_length _ _
      _ ≤ 2 * k := by simp only [List.length_take]; omega

/-- **Shifted windows are close in edit distance.** For a list `x` over a type whose Boolean
equality test agrees with equality and natural numbers `i`, `j`, `m`, the windows
`x.extract i (i + m)` and `x.extract j (j + m)` of length at most `m` starting at `i` and at `j` are
at distance at most `2 * Nat.dist i j`: delete the first `|i - j|` elements of one and append the
next `|i - j|` elements of `x`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Appendix A, proof of Lemma 4.3
(`ed (X [1, m], X [1 + k, m + k]) ≤ 2k`), and Corollary 4.4(a). -/
theorem editDistance_extract_le (x : List α) (i j m : ℕ) :
    (editDistance (x.extract i (i + m)) (x.extract j (j + m))).ret.distance ≤
      2 * Nat.dist i j := by
  simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  wlog hij : i ≤ j generalizing i j
  · rw [editDistance_comm, Nat.dist_comm]
    exact this j i (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.dist_eq_sub_of_le hij, Nat.add_sub_cancel_left]
  have h := editDistance_take_drop_take_le (x.drop i) m k
  rwa [List.drop_drop] at h

end Cslib.Algorithms.Lean
