/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.RimScores

/-!
# Reading the stacking along a padded signed power

The point at the beginning of each letter is obtained by the inverse action of its preceding
prefix. Complete windings fix the basepoint. A backwards partial winding is the inverse of a
suffix, so, at the fixed basepoint, it gives the same point as the complementary forward prefix.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Monoid.Coprod

variable {A X : Type*} [Group A] [LinearOrder X] (act : A ∗ A →* X ≃o X)

/-- Terminal point obtained by reading a list of letters from `x` in multiplication order. -/
@[expose] public def follow (l : List (Syllable A)) (x : X) : X := act (spellingValue l)⁻¹ x

private theorem follow_nil (x : X) : follow act [] x = x := by
  simp [follow, spellingValue, RelIso.one_apply]

private theorem follow_append (u v : List (Syllable A)) (x : X) :
    follow act (u ++ v) x = follow act v (follow act u x) := by
  simp [follow, spellingValue, RelIso.mul_apply]

private theorem follow_rev (u : List (Syllable A)) (x : X) :
    follow act (reverseSpelling u) (follow act u x) = x := by
  simp [follow, value_reverse]

private abbrev wind (u : List (Syllable A)) (d : ℕ) := (List.replicate d u).flatten

private theorem wind_fixed {u : List (Syllable A)} {x : X} (fixed : follow act u x = x) (d : ℕ) :
    follow act (wind u d) x = x := by
  induction d with
  | zero => exact follow_nil act x
  | succ d ih =>
    simpa only [wind, List.replicate_succ, List.flatten_cons, follow_append, fixed] using ih

private theorem prefix_wind {u : List (Syllable A)} {x : X} (fixed : follow act u x = x)
    (d j : ℕ) (hj : j ≤ (wind u d).length) :
    follow act ((wind u d).take j) x = follow act (u.take (j % u.length)) x := by
  induction d generalizing j with
  | zero => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; simp [wind]
  | succ d ih =>
    change j ≤ (u ++ wind u d).length at hj
    change follow act ((u ++ wind u d).take j) x = _
    by_cases lt : j < u.length
    · rw [List.take_append_of_le_length lt.le, Nat.mod_eq_of_lt lt]
    · have le := Nat.le_of_not_lt lt
      rw [List.take_append, List.take_of_length_le le, follow_append, fixed,
        ih (j - u.length) (by simp only [List.length_append] at hj; omega)]
      have m : (j - u.length) % u.length = j % u.length := by
        conv_rhs => rw [← Nat.sub_add_cancel le]; simp
      rw [m]

private theorem reverse_prefix (w : List (Syllable A)) (j : ℕ) :
    (reverseSpelling w).take j = reverseSpelling (w.drop (w.length - j)) := by
  simp [reverseSpelling, List.take_reverse]

private theorem suffix_backwards {w : List (Syllable A)} {x : X} (fixed : follow act w x = x)
    (j : ℕ) : follow act (reverseSpelling (w.drop j)) x = follow act (w.take j) x := by
  have eq : follow act (w.drop j) (follow act (w.take j) x) = x := by
    rw [← follow_append, List.take_append_drop, fixed]
  exact (congrArg (follow act (reverseSpelling (w.drop j))) eq).symm.trans
    (follow_rev act (w.drop j) (follow act (w.take j) x))

/-- The prefix height at any genuine occurrence equals the height at its exact primitive
word index. In particular this agrees with the index used to distinguish matched rim corners. -/
public theorem padded_prefix_height {w : List (Syllable A)} {x : X} (fixed : follow act w x = x)
    (k : ℤ) {j : ℕ} (hj : 0 < j) (hr : j < (paddedRim w k).length) :
    follow act ((paddedRim w k).take j) x = follow act (w.take (rimIndex w.length k j)) x := by
  cases k with
  | ofNat d =>
    have pos : ¬(d : ℤ) < 0 := by omega
    change j < (wind w d ++ [(⟨false, 1⟩ : Syllable A)]).length at hr
    have le : j ≤ (wind w d).length := by simpa using hr
    change follow act ((wind w d ++ [(⟨false, 1⟩ : Syllable A)]).take j) x = _
    rw [List.take_append_of_le_length le]; simpa [rimIndex, pos] using prefix_wind act fixed d j le
  | negSucc d =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have neg : Int.negSucc d < 0 := by omega
    have fixed' : follow act (reverseSpelling w) x = x := by
      simpa only [fixed] using follow_rev act w x
    simp only [paddedRim, powerSpelling, neg, ite_true, List.length_cons] at hr ⊢
    change j + 1 < (wind (reverseSpelling w) (d + 1)).length + 1 at hr
    change follow act (⟨false, 1⟩ :: (wind (reverseSpelling w) (d + 1)).take j) x = _
    have pad (u : List (Syllable A)) : follow act (⟨false, 1⟩ :: u) x = follow act u x := by
      simp [follow, spellingValue, syllableValue]
    rw [pad, prefix_wind act fixed' _ _ (by omega), reverse_prefix, suffix_backwards act fixed]
    simp only [rimIndex, neg, ite_true, Nat.succ_sub_one, reverseSpelling, List.length_reverse,
      List.length_map]
    by_cases zero : j % w.length = 0
    · simp [zero, fixed, follow_nil]
    · by_cases empty : w.length = 0
      · rw [List.length_eq_zero_iff.mp empty]; simp
      · rw [Nat.mod_eq_of_lt (show w.length - j % w.length < w.length by omega)]

/-- A complete padded signed winding fixes the basepoint of the original closed trace. -/
public theorem padded_fixed {w : List (Syllable A)} {x : X} (fixed : follow act w x = x) (k : ℤ) :
    follow act (paddedRim w k) x = x := by
  have rev : follow act (reverseSpelling w) x = x := by simpa only [fixed] using follow_rev act w x
  cases k with
  | ofNat d => simpa [follow, rim_value, value_replicate] using wind_fixed act fixed d
  | negSucc d =>
    simpa [follow, rim_value, value_replicate, value_reverse, zpow_negSucc] using
      (wind_fixed act rev (d + 1))

/-- Following a single syllable takes its prefix height to the next one cyclically. -/
public theorem follow_rotate {w : List (Syllable A)} {x : X} (fixed : follow act w x = x)
    (j : Fin w.length) :
    act (syllableValue (w.get j))⁻¹ (follow act (w.take j.val) x) =
      follow act (w.take (finRotate w.length j).val) x := by
  have succ : follow act (w.take (j.val + 1)) x =
      act (syllableValue (w.get j))⁻¹ (follow act (w.take j.val) x) := by
    rw [List.take_succ_eq_append_getElem j.isLt, follow_append]; simp [follow, spellingValue]
  rw [← succ]
  cases w with
  | nil => exact Fin.elim0 j
  | cons a l =>
    by_cases h : j.val < l.length
    · rw [show finRotate (a :: l).length j = ⟨j.val + 1, by simp; omega⟩ from finRotate_of_lt h]
    · obtain eq : j = Fin.last l.length := Fin.ext (by have hj := j.isLt; simp at hj; dsimp; omega)
      subst j
      rw [show finRotate (a :: l).length (Fin.last _) = 0 from finRotate_last]
      simpa [follow_nil] using fixed

end MathlibExt.GroupTheory.WiegoldNormalRank
