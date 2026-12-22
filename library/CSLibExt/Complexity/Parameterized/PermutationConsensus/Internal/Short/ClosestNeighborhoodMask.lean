/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortSolver

/-! # Closest Neighborhood Mask -/

@[expose] public section

namespace Cslib.Complexity.ClosestNeighborhoodMask

open Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace (Close neighborhood
  mem_neighborhood)

/- Widen a mask by one position, with an explicitly supplied bit to the left of the list. -/
def passFrom (prev : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (prev || b || bs.headD false) :: passFrom b bs

/- Widen once, taking the missing left and right endpoint bits to be false. -/
def widen (xs : List Bool) : List Bool := passFrom false xs

/- Repeat widening exactly `t` times. -/
def dilate : ℕ → List Bool → List Bool
  | 0, xs => xs
  | t + 1, xs => dilate t (widen xs)

@[simp] lemma length_passFrom (prev : Bool) (xs : List Bool) : (passFrom prev xs).length =
  xs.length := by
  induction xs generalizing prev with
  | nil => rfl
  | cons b bs ih => simp [passFrom, ih]

@[simp] lemma length_widen (xs : List Bool) : (widen xs).length = xs.length := length_passFrom ..

@[simp] lemma length_dilate (t : ℕ) (xs : List Bool) : (dilate t xs).length = xs.length := by
  induction t generalizing xs with
  | zero => rfl
  | succ t ih => simp [dilate, ih]

/- The mask is marked at a valid true index; an out-of-range index is never marked. -/
def Marked (xs : List Bool) (i : ℕ) : Prop := xs[i]? = some true

instance (xs : List Bool) (i : ℕ) : Decidable (Marked xs i) :=
  inferInstanceAs (Decidable (xs[i]? = some true))

@[simp] lemma not_marked_nil (i : ℕ) : ¬ Marked [] i := by simp [Marked]
@[simp] lemma marked_cons_zero (b : Bool) (bs : List Bool) : Marked (b :: bs) 0 ↔ b = true := by
  simp [Marked]
@[simp] lemma marked_cons_succ (b : Bool) (bs : List Bool) (i : ℕ) :
    Marked (b :: bs) (i + 1) ↔ Marked bs i := by simp [Marked]

private lemma marked_zero_iff_headD (xs : List Bool) : Marked xs 0 ↔ xs.headD false = true := by
  cases xs <;> simp

private lemma marked_passFrom (prev : Bool) (xs : List Bool) (i : ℕ) :
    Marked (passFrom prev xs) i ↔ i < xs.length ∧
      (Marked xs i ∨ Marked xs (i + 1) ∨ (if i = 0 then prev = true else Marked xs (i - 1))) := by
  induction xs generalizing prev i with
  | nil => simp [passFrom]
  | cons b bs ih =>
    cases i with
    | zero =>
      simp [passFrom, marked_zero_iff_headD, Bool.or_eq_true]
      tauto
    | succ j =>
      simp only [passFrom, marked_cons_succ, List.length_cons, Nat.succ_lt_succ_iff, ih,
        Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      cases j <;> simp

/- Absolute distance at most `t`, using only natural-number inequalities. -/
def Near (t i j : ℕ) : Prop := i ≤ j + t ∧ j ≤ i + t

lemma marked_widen (xs : List Bool) (i : ℕ) (hi : i < xs.length) :
    Marked (widen xs) i ↔ ∃ j < xs.length, Marked xs j ∧ Near 1 i j := by
  have bound {j : ℕ} (hj : Marked xs j) : j < xs.length := by
    by_contra h
    have hz : xs[j]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt h)
    unfold Marked at hj
    simp [hz] at hj
  rw [widen, marked_passFrom]
  simp only [hi, true_and]
  constructor
  · intro h
    rcases h with h | h | h
    · exact ⟨i, hi, h, by unfold Near; omega⟩
    · exact ⟨i + 1, bound h, h, by unfold Near; omega⟩
    · by_cases hz : i = 0
      · simp [hz] at h
      · rw [ite_eq_right hz] at h
        exact ⟨i - 1, bound h, h, by unfold Near; omega⟩
  · rintro ⟨j, hj, hm, h⟩
    unfold Near at h
    have he : j = i ∨ j = i + 1 ∨ (i ≠ 0 ∧ j = i - 1) := by omega
    rcases he with rfl | rfl | ⟨hn, rfl⟩
    · exact Or.inl hm
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (by simpa only [ite_eq_right hn]))

private lemma near_split {n t i k : ℕ} (hi : i < n) (hk : k < n) :
    Near (t + 1) i k ↔ ∃ j < n, Near t i j ∧ Near 1 j k := by
  constructor
  · intro h
    by_cases he : Near t i k
    · exact ⟨k, hk, he, by unfold Near; omega⟩
    unfold Near at h he
    by_cases hik : i < k
    · exact ⟨k - 1, by omega, by unfold Near; omega, by unfold Near; omega⟩
    · exact ⟨k + 1, by omega, by unfold Near; omega, by unfold Near; omega⟩
  · rintro ⟨j, _, h₁, h₂⟩
    unfold Near at *
    omega

lemma marked_dilate (t : ℕ) (xs : List Bool) (i : ℕ) (hi : i < xs.length) :
    Marked (dilate t xs) i ↔ ∃ j < xs.length, Marked xs j ∧ Near t i j := by
  induction t generalizing xs with
  | zero =>
    simp only [dilate]
    constructor
    · intro hm
      exact ⟨i, hi, hm, by unfold Near; omega⟩
    · rintro ⟨j, _, hm, hj⟩
      have he : j = i := by unfold Near at hj; omega
      simpa only [he] using hm
  | succ t ih =>
    rw [dilate, ih (widen xs) (by simpa only [length_widen] using hi)]
    simp only [length_widen]
    constructor
    · rintro ⟨j, hj, hem, h₁⟩
      obtain ⟨k, hk, hm, h₂⟩ := (marked_widen xs j hj).mp hem
      exact ⟨k, hk, hm, (near_split hi hk).mpr ⟨j, hj, h₁, h₂⟩⟩
    · rintro ⟨k, hk, hm, h⟩
      obtain ⟨j, hj, h₁, h₂⟩ := (near_split hi hk).mp h
      exact ⟨j, hj, (marked_widen xs j hj).mpr ⟨k, hk, hm, h₂⟩, h₁⟩

/- The seed finset encoded by a raw mask. -/
def seeds (xs : List Bool) : Finset (Fin xs.length) := Finset.univ.filter fun i => Marked xs i.val

lemma marked_dilate_iff_neighborhood (t : ℕ) (xs : List Bool) (i : Fin xs.length) :
    Marked (dilate t xs) i.val ↔ i ∈ neighborhood t (seeds xs) := by
  rw [marked_dilate t xs i.val i.isLt, mem_neighborhood]
  simp only [seeds, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hm, hn⟩
    exact ⟨⟨j, hj⟩, hm, hn⟩
  · rintro ⟨j, hm, hn⟩
    exact ⟨j.val, j.isLt, hm, hn⟩

/- The output is the neighborhood's characteristic mask in ascending position order. -/
theorem dilate_eq_neighborhood (t : ℕ) (xs : List Bool) :
    dilate t xs = List.ofFn fun i => decide (i ∈ neighborhood t (seeds xs)) := by
  apply List.ext_getElem (by rw [length_dilate, List.length_ofFn])
  intro i hi hj
  have hbound : i < xs.length := by simpa only [length_dilate] using hi
  let j : Fin xs.length := ⟨i, hbound⟩
  have h := marked_dilate_iff_neighborhood t xs j
  change (dilate t xs)[i]? = some true ↔ j ∈ neighborhood t (seeds xs) at h
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h
  have he : decide (j ∈ neighborhood t (seeds xs)) = true ↔ j ∈ neighborhood t (seeds xs) := by simp
  simpa only [List.getElem_ofFn] using Bool.eq_iff_iff.mpr (h.trans he.symm)

@[simp] lemma dilate_nil (t : ℕ) : dilate t [] = [] := by
  have h := length_dilate t []
  exact List.length_eq_zero_iff.mp h

end Cslib.Complexity.ClosestNeighborhoodMask
