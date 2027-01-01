/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import MathlibExt.NumberTheory.PFrobeniusStarNumbers
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic for the one- and two-Sylvester counts of consecutive star numbers

These proofs come from `PFrobeniusStarNumbersPSylvesterCountOneStar` and
`PFrobeniusStarNumbersPSylvesterCountTwoStar`. The three star relations reduce pairs of
coefficients. The difference lemmas classify the possible differences between bounded pairs
with equal residues, and the sum lemmas total the weights on each rectangle of pairs.
-/

public section

namespace MathlibExt.NumberTheory.PFrobeniusStarSylvester

open MetaMathlibExt.StarNumber (star star_succ_eq star_succ_mul_inverse_modEq)

theorem star_coprime_succ (n : ℕ) :
    (star n).Coprime (star (n + 1)) := by
  exact (Nat.coprime_of_mul_modEq_one _ (star_succ_mul_inverse_modEq n)).symm

theorem star_coprime_twelve (n : ℕ) : (star n).Coprime 12 := by
  have h := star_coprime_succ n
  rw [star_succ_eq n, Nat.coprime_self_add_right] at h
  exact h.of_dvd_right (dvd_mul_right 12 n)

theorem star_relation_left (n : ℕ) (hn : 6 ≤ n) :
    (2 * n + 1) * star (n + 1) = (n + 1) * star n + n * star (n + 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [MetaMathlibExt.StarNumber.star, show k + 1 - 1 = k by omega,
    show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 2 - 1 = k + 2 by omega]
  ring

theorem star_relation_middle (n : ℕ) (hn : 6 ≤ n) :
    (2 * n - 10) * star (n + 1) + (2 * n + 1) * star (n + 2) =
      (4 * n + 3) * star n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  simp only [MetaMathlibExt.StarNumber.star, show 2 * (k + 6) - 10 = 2 * k + 2 by omega,
    show k + 6 - 1 = k + 5 by omega, show k + 6 + 1 - 1 = k + 6 by omega,
    show k + 6 + 2 - 1 = k + 7 by omega]
  ring

theorem star_relation_right (n : ℕ) (hn : 6 ≤ n) :
    (3 * n + 1) * star (n + 2) = 11 * star (n + 1) + (3 * n + 2) * star n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [MetaMathlibExt.StarNumber.star, show k + 1 - 1 = k by omega,
    show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 2 - 1 = k + 2 by omega]
  ring

theorem difference_zero (n dy dz : ℤ) (hn : 6 ≤ n)
    (hy0 : -(2 * n) ≤ dy) (hy1 : dy ≤ 2 * n)
    (he : n * dy + (2 * n + 1) * dz = 0) : dy = 0 ∧ dz = 0 := by
  have hd : n ∣ dz := by
    refine ⟨-(dy + 2 * dz), ?_⟩
    nlinarith [he]
  obtain ⟨k, hk⟩ := hd
  have hey : dy + (2 * n + 1) * k = 0 := by
    have h : n * (dy + (2 * n + 1) * k) = 0 := by nlinarith [he]
    exact (mul_eq_zero.mp h).resolve_left (by omega)
  have hk0 : k = 0 := by
    by_contra hk0
    have hkpos : 1 ≤ k ∨ k ≤ -1 := by omega
    rcases hkpos with hkpos | hkneg
    · nlinarith [mul_nonneg (show 0 ≤ 2 * n + 1 by omega) (show 0 ≤ k - 1 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ 2 * n + 1 by omega) (show 0 ≤ -1 - k by omega)]
  constructor <;> simp_all

theorem difference_one (n dy dz : ℤ) (hn : 6 ≤ n)
    (hy1 : dy ≤ 2 * n) (hz1 : dz ≤ 3 * n)
    (he : n * dy + (2 * n + 1) * dz = 6 * n * (n - 1) + 1) :
    dy = 2 * n - 10 ∧ dz = 2 * n + 1 := by
  have hd : n ∣ dz - 1 := by
    refine ⟨6 * n - 6 - dy - 2 * dz, ?_⟩
    nlinarith [he]
  obtain ⟨k, hk⟩ := hd
  have hey : dy = 6 * n - 8 - (2 * n + 1) * k := by
    have h : n * (dy - (6 * n - 8 - (2 * n + 1) * k)) = 0 := by
      nlinarith [he]
    have h0 := (mul_eq_zero.mp h).resolve_left (show n ≠ 0 by omega)
    omega
  have hklo : 2 ≤ k := by
    by_contra! hklo
    nlinarith [mul_nonneg (show 0 ≤ 2 * n + 1 by omega) (show 0 ≤ 1 - k by omega)]
  have hkhi : k ≤ 2 := by
    by_contra! hkhi
    nlinarith [mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ k - 3 by omega)]
  have hk2 : k = 2 := by omega
  subst k
  constructor <;> nlinarith

theorem difference_classification (n dy dz : ℤ) (hn : 6 ≤ n)
    (hy0 : -(2 * n) ≤ dy) (hy1 : dy ≤ 2 * n)
    (hz0 : -(3 * n) ≤ dz) (hz1 : dz ≤ 3 * n)
    (hd : 6 * n * (n - 1) + 1 ∣ n * dy + (2 * n + 1) * dz) :
    (dy = 0 ∧ dz = 0) ∨
      (dy = 2 * n - 10 ∧ dz = 2 * n + 1) ∨
      (dy = -(2 * n - 10) ∧ dz = -(2 * n + 1)) := by
  obtain ⟨t, ht⟩ := hd
  let a := 6 * n * (n - 1) + 1
  have ha : 0 < a := by dsimp [a]; nlinarith
  have hupper : n * dy + (2 * n + 1) * dz ≤ 8 * n ^ 2 + 3 * n := by
    nlinarith [mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ 2 * n - dy by omega),
      mul_nonneg (show 0 ≤ 2 * n + 1 by omega) (show 0 ≤ 3 * n - dz by omega)]
  have hlower : -(8 * n ^ 2 + 3 * n) ≤ n * dy + (2 * n + 1) * dz := by
    nlinarith [mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ dy + 2 * n by omega),
      mul_nonneg (show 0 ≤ 2 * n + 1 by omega) (show 0 ≤ dz + 3 * n by omega)]
  have habound : 8 * n ^ 2 + 3 * n < 2 * a := by
    dsimp [a]
    nlinarith [mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n - 6 by omega)]
  change n * dy + (2 * n + 1) * dz = a * t at ht
  have htlo : -1 ≤ t := by
    by_contra! htlo
    nlinarith [mul_nonneg (le_of_lt ha) (show 0 ≤ -2 - t by omega)]
  have hthi : t ≤ 1 := by
    by_contra! hthi
    nlinarith [mul_nonneg (le_of_lt ha) (show 0 ≤ t - 2 by omega)]
  have hcases : t = 0 ∨ t = 1 ∨ t = -1 := by omega
  rcases hcases with rfl | rfl | rfl
  · left
    apply difference_zero n dy dz hn hy0 hy1
    simpa using ht
  · right; left
    apply difference_one n dy dz hn hy1 hz1
    simpa [a] using ht
  · right; right
    have h := difference_one n (-dy) (-dz) hn (by omega) (by omega) (by
      dsimp [a] at ht
      nlinarith [ht])
    omega

theorem fin_sum_twice (m : ℕ) :
    2 * (∑ i : Fin m, i.val) = m * (m - 1) := by
  rw [show (∑ i : Fin m, i.val) = ∑ i ∈ Finset.range m, i from
    Fin.sum_univ_eq_sum_range (fun i : ℕ => i) m]
  simpa [Nat.mul_comm] using Finset.sum_range_id_mul_two m

theorem rectangle_sum_twice (b c m k y0 z0 : ℕ) :
    2 * (∑ i : Fin m, ∑ j : Fin k, ((y0 + i.val) * b + (z0 + j.val) * c)) =
      b * k * (2 * m * y0 + m * (m - 1)) +
        c * m * (2 * k * z0 + k * (k - 1)) := by
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  calc
    _ = b * k * (2 * m * y0 + 2 * (∑ i : Fin m, i.val)) +
        c * m * (2 * k * z0 + 2 * (∑ j : Fin k, j.val)) := by ring
    _ = _ := by rw [fin_sum_twice, fin_sum_twice]

end MathlibExt.NumberTheory.PFrobeniusStarSylvester
