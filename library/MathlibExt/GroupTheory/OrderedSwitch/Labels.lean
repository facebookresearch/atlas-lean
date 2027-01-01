/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Repeating patterns with separated occurrences

Each position in a binary labeling of the integers has a period of its own, but the labeling
has no common nonzero period. Any finite pattern can therefore be enlarged to separate its
occurrences by a prescribed distance, while still occurring along an arithmetic progression.
-/

open Set

namespace OrderedSwitch

/-- The positions where the exponent of two in `3 * k + 1` is even. -/
public def label : Set ℤ :=
  {k | ∃ (n : ℕ) (m : ℤ), Even n ∧ Odd m ∧ 3 * k + 1 = 2 ^ n * m}

/-- Shifts preserving the labels at all the positions in `s`. -/
@[expose] public def matchesAt (s : Finset ℤ) : Set ℤ :=
  {k | ∀ r ∈ s, r + k ∈ label ↔ r ∈ label}

private lemma factor {t : ℤ} (ht : t ≠ 0) : ∃ (n : ℕ) (m : ℤ), Odd m ∧ t = 2 ^ n * m := by
  obtain ⟨n, m, ho, e⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_pos.mpr ht).ne'
  have h : (t.natAbs : ℤ) = 2 ^ n * m := by exact_mod_cast e
  have hm : Odd (m : ℤ) := by exact_mod_cast ho
  rcases Int.natAbs_eq t with h' | h'
  · exact ⟨n, m, hm, h'.trans h⟩
  · exact ⟨n, -(m : ℤ), by simpa using hm, by rw [h', h, mul_neg]⟩

private lemma exponent_le {n p : ℕ} {m q : ℤ} (hm : Odd m)
    (he : 2 ^ n * m = 2 ^ p * q) : p ≤ n := by
  by_contra! h
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd, pow_add, pow_succ] at he
  have : m = 2 * (2 ^ d * q) := by
    apply mul_left_cancel₀ (pow_ne_zero n (by decide : (2 : ℤ) ≠ 0))
    rw [he]
    ring
  exact (Int.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr ⟨_, this⟩)

private lemma label_iff {k m : ℤ} {n : ℕ} (hm : Odd m) (he : 3 * k + 1 = 2 ^ n * m) :
    k ∈ label ↔ Even n := by
  constructor
  · rintro ⟨p, q, hp, hq, e⟩
    have eq := he.symm.trans e
    rwa [le_antisymm (exponent_le hq eq.symm) (exponent_le hm eq)]
  · exact fun hn ↦ ⟨n, m, hn, hm, he⟩

private lemma repeats (r : ℤ) : ∃ M : ℤ, 0 < M ∧ ∀ k : ℤ, M ∣ k → (r + k ∈ label ↔ r ∈ label) := by
  obtain ⟨n, m, hm, he⟩ := factor (show 3 * r + 1 ≠ 0 by omega)
  refine ⟨2 ^ n * 2, mul_pos (pow_pos (by decide) _) (by decide), ?_⟩
  rintro _ ⟨j, rfl⟩
  rw [label_iff hm he]
  apply label_iff (m := m + 6 * j) (by rw [Int.odd_iff] at hm ⊢; omega)
  linear_combination he

private lemma distinguishes {t : ℤ} (ht : t ≠ 0) : ∃ r, ¬(r + t ∈ label ↔ r ∈ label) := by
  obtain ⟨n, m, hm, he⟩ := factor ht
  have witness (j : ℕ) : ∃ r : ℤ, 3 * r + 1 = 2 ^ j * (-1) ^ j := by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨-2 * r - 1, ?_⟩
      rw [pow_succ, pow_succ]
      linear_combination -2 * hr
  obtain ⟨r, hr⟩ := witness (n + 1)
  have hodd : Odd ((-1 : ℤ) ^ (n + 1)) := (show Odd (-1 : ℤ) by decide).pow
  have ho : Odd (2 * (-1 : ℤ) ^ (n + 1) + 3 * m) := by
    rw [Int.odd_iff] at hm ⊢
    omega
  have e : 3 * (r + t) + 1 = 2 ^ n * (2 * (-1) ^ (n + 1) + 3 * m) := by
    rw [pow_succ (2 : ℤ)] at hr
    linear_combination hr + 3 * he
  refine ⟨r, ?_⟩
  rw [label_iff ho e, label_iff hodd hr, Nat.even_add_one]
  tauto

/-- Every finite pattern at zero repeats at all multiples of some positive integer. -/
public theorem matchesAt_period (s : Finset ℤ) :
    ∃ M : ℤ, 0 < M ∧ ∀ k : ℤ, M ∣ k → k ∈ matchesAt s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp [matchesAt]⟩
  | @insert r s _ ih =>
    obtain ⟨M, hM, hm⟩ := ih
    obtain ⟨N, hN, hn⟩ := repeats r
    refine ⟨M * N, mul_pos hM hN, fun k hk i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact hn k (dvd_of_mul_left_dvd hk)
    · exact hm k (dvd_of_mul_right_dvd hk) i h

/-- An extension of any finite pattern has occurrences more than `R` apart. -/
public theorem matchesAt_separate (s : Finset ℤ) (R : ℕ) :
    ∃ u : Finset ℤ, s ⊆ u ∧ ∀ j ∈ matchesAt u, ∀ k ∈ matchesAt u, j < k → j + R < k := by
  induction R with
  | zero => exact ⟨s, le_rfl, by simp⟩
  | succ R ih =>
    obtain ⟨u, hsu, hu⟩ := ih
    obtain ⟨r, hr⟩ := distinguishes (show (R : ℤ) + 1 ≠ 0 by omega)
    let v := insert r (insert (r + (R + 1 : ℤ)) u)
    have huv : u ⊆ v := fun i hi ↦ by simp [v, hi]
    have sub : matchesAt v ⊆ matchesAt u := fun _ h i hi ↦ h i (huv hi)
    refine ⟨v, hsu.trans huv, fun j hj k hk hjk ↦ ?_⟩
    have h := hu _ (sub hj) _ (sub hk) hjk
    by_contra! h'
    apply hr
    have e : r + (R + 1 : ℤ) + j = r + k := by omega
    rw [← hj (r + (R + 1 : ℤ)) (by simp [v]), e]
    exact hk r (by simp [v])

end OrderedSwitch
