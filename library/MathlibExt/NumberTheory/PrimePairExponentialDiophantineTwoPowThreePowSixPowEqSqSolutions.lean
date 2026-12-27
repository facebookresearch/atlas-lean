/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Order.Ring.Int
public import MathlibExt.NumberTheory.PrimePairOneAddTwoPowMulPowEqSq
public import MathlibExt.NumberTheory.PrimePairPowAddPowEqSq
public import MathlibExt.NumberTheory.PrimePairPowAddTwoPowEvenMulPowEqSq
public import MathlibExt.NumberTheory.PrimePairPowSubPowEqSq
public import MathlibExt.NumberTheory.PrimePairPowSubTwoPowOddMulPowEqSq
public import MathlibExt.NumberTheory.PrimePairTwoPowEvenMulPowSubPowEqSq
public import MathlibExt.NumberTheory.PrimePairTwoPowOddMulPowSubPowEqSq
public import MathlibExt.NumberTheory.PrimePowAddOneEqSq
public import MathlibExt.NumberTheory.ThreePowEqSqAddTwoIff
public import MathlibExt.NumberTheory.TwoAddSevenPowEqSqIff
public import MathlibExt.NumberTheory.PrimePairExponentialDiophantinePrimePairPowAddTwoPowOddMulPowNeSq
public import MathlibExt.NumberTheory.PrimePairExponentialDiophantineTwoMulSqAddOneEqThreePowIff
public import MathlibExt.NumberTheory.PrimePairExponentialDiophantineTeraiPythagoreanOfPrimeOfModEight

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The exponential equations for the prime pair (2, 3)

`MetaMathlibExt.two_pow_three_pow_six_pow_eq_sq_solutions` classifies the squares obtained
by adding or subtracting powers of 2 and powers of 3 or 6.
-/

namespace MetaMathlibExt

section Helpers

private lemma three_mod_eight (y : ℕ) : 3 ^ y % 8 = if y % 2 = 0 then 1 else 3 := by
  obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' y
  · have h := (show (3 : ℕ) ^ 2 ≡ 1 [MOD 8] by decide).pow b
    simpa [Nat.ModEq, pow_mul, show 2 * b % 2 = 0 by omega] using h
  · have h := ((show (3 : ℕ) ^ 2 ≡ 1 [MOD 8] by decide).pow b).mul
      (Nat.ModEq.refl 3)
    simpa [Nat.ModEq, pow_succ, pow_mul, show (2 * b + 1) % 2 = 1 by omega] using h

private lemma sq_mod_eight (z : ℕ) :
    z ^ 2 % 8 = if z % 2 = 1 then 1 else if z % 4 = 0 then 0 else 4 := by
  have hz : z % 8 < 8 := Nat.mod_lt _ (by decide)
  have h₂ : z % 8 % 2 = z % 2 := by omega
  have h₄ : z % 8 % 4 = z % 4 := by omega
  rw [← h₂, ← h₄, Nat.pow_mod]
  interval_cases h : z % 8 <;> decide

private lemma three_odd (y : ℕ) : (3 : ℕ) ^ y % 2 = 1 := by
  have h := three_mod_eight y
  split at h <;> omega

private lemma two_pow_even_mod {x : ℕ} (hx : x ≠ 0) : (2 : ℕ) ^ x % 2 = 0 :=
  Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self _ hx)

private lemma three_pow_eq_of_pow_eq {a b : ℕ} (h : (3 : ℕ) ^ a = 3 ^ b) : a = b :=
  Nat.pow_right_injective (by decide) h

private lemma three_pow_add_one {y n : ℕ} (hy : y ≠ 0) (h : 3 ^ y + 1 = 2 ^ n) :
    y = 1 ∧ n = 2 := by
  have hpow : 3 ≤ 3 ^ y := Nat.le_self_pow hy 3
  have hn : n < 3 := by
    by_contra! hn
    have hd : 8 ∣ (2 : ℕ) ^ n := pow_dvd_pow 2 hn
    have hm := three_mod_eight y
    split at hm <;> omega
  interval_cases n <;> norm_num at *
  all_goals first | omega | exact three_pow_eq_of_pow_eq (b := 1) h

private lemma two_pow_add_one {y n : ℕ} (h : 2 ^ n + 1 = 3 ^ y) :
    (y, n) = (1, 1) ∨ (y, n) = (2, 3) := by
  by_cases hn : n < 3
  · interval_cases n <;> norm_num at h ⊢
    · have := three_odd y
      omega
    · exact three_pow_eq_of_pow_eq (b := 1) h.symm
    · have hm := three_mod_eight y
      split at hm <;> omega
  · have hd : 8 ∣ (2 : ℕ) ^ n := pow_dvd_pow 2 (show 3 ≤ n by omega)
    obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' y
    · rw [Nat.mul_comm 2 b, pow_mul] at h
      rcases (prime_pow_add_one_eq_sq_iff Nat.prime_two n (3 ^ b)).mp h with hs | hs
      · simp only [Prod.mk.injEq] at hs
        obtain ⟨_, hn', he⟩ := hs
        have hb : b = 1 := three_pow_eq_of_pow_eq (b := 1) he
        exact Or.inr (by simp [hb, hn'])
      · have hp := congrArg Prod.fst hs
        norm_num at hp
    · have hm := three_mod_eight (2 * b + 1)
      simp only [show (2 * b + 1) % 2 ≠ 0 by omega, ite_false] at hm
      omega

private lemma sq_eq_sq_add_three_pow {u y z : ℕ} (h₃ : ¬3 ∣ u)
    (h : u ^ 2 + 3 ^ y = z ^ 2) : 2 * u + 1 = 3 ^ y ∧ z = u + 1 := by
  have hzu : u < z := by
    by_contra! hzu
    have := Nat.pow_le_pow_left hzu 2
    have : 0 < (3 : ℕ) ^ y := by positivity
    omega
  obtain ⟨d, rfl⟩ : ∃ d, z = u + d := ⟨z - u, by omega⟩
  -- Both factors are powers of three. If both were divisible by three, so would their gap.
  have hd : d * (d + 2 * u) = 3 ^ y := by nlinarith only [h]
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (Dvd.intro _ hd)
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (Dvd.intro_left _ hd)
  have ha0 : a = 0 := by
    by_contra hne
    have hbne : b ≠ 0 := by
      intro hzero
      simp [hzero] at hb
      omega
    have hda : 3 ∣ d := ha ▸ dvd_pow_self 3 hne
    have hdb : 3 ∣ d + 2 * u := hb ▸ dvd_pow_self 3 hbne
    exact h₃ (by omega)
  have hd1 : d = 1 := by simpa [ha0] using ha
  exact ⟨by simpa [hd1, Nat.add_comm] using hd, by rw [hd1]⟩

private lemma add_three {x y z : ℕ} (h : (2 : ℤ) ^ x + 3 ^ y = (z : ℤ) ^ 2) :
    (x, y, z) = (0, 1, 2) ∨ (x, y, z) = (3, 0, 3) ∨ (x, y, z) = (4, 2, 5) := by
  have hn : (2 : ℕ) ^ x + 3 ^ y = z ^ 2 := by exact_mod_cast h
  by_cases hy : y = 0
  · subst y
    have hs := (prime_pow_add_one_eq_sq_iff Nat.prime_two x z).mp (by simpa using hn)
    simpa using hs
  by_cases hx : x = 0
  · subst x
    have hs := (prime_pow_add_one_eq_sq_iff Nat.prime_three y z).mp
      (by simpa [add_comm] using hn)
    simpa using hs
  obtain ⟨a, ha | ha⟩ := Nat.even_or_odd' x
  · subst x
    have h₃ : ¬3 ∣ (2 : ℕ) ^ a :=
      fun hd => (by decide : ¬3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow hd)
    rw [Nat.mul_comm 2 a, pow_mul] at hn
    obtain ⟨he, hz⟩ := sq_eq_sq_add_three_pow h₃ hn
    rw [← pow_succ'] at he
    rcases two_pow_add_one he with hs | hs
    · simp only [Prod.mk.injEq] at hs
      omega
    · simp only [Prod.mk.injEq] at hs
      obtain ⟨rfl, ha⟩ := hs
      obtain rfl : a = 2 := by omega
      norm_num at hz ⊢
      exact hz
  · exfalso
    have hm := ((show (2 : ℕ) ^ 2 ≡ 1 [MOD 3] by decide).pow a).mul
      (Nat.ModEq.refl 2)
    have hm' : (2 : ℕ) ^ x % 3 = 2 := by
      simpa [ha, Nat.ModEq, pow_succ, pow_mul] using hm
    have hd : 3 ∣ (3 : ℕ) ^ y := dvd_pow_self _ hy
    have hz : z ^ 2 % 3 = 0 ∨ z ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod]
      have := Nat.mod_lt z (by decide : 0 < 3)
      interval_cases z % 3 <;> decide
    omega

private lemma sub_three {x y z : ℕ} (h : (2 : ℤ) ^ x - 3 ^ y = (z : ℤ) ^ 2) :
    (x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 0, 1) ∨ (x, y, z) = (2, 1, 1) := by
  have hn : (2 : ℕ) ^ x = 3 ^ y + z ^ 2 := by
    exact_mod_cast (show (2 : ℤ) ^ x = 3 ^ y + (z : ℤ) ^ 2 by linarith only [h])
  by_cases hy : y = 0
  · subst y
    have hx : x < 2 := by
      by_contra! hx
      have hd : 4 ∣ (2 : ℕ) ^ x := pow_dvd_pow 2 hx
      have hm := sq_mod_eight z
      simp only [pow_zero] at hn
      split at hm
      · omega
      · split at hm <;> omega
    have hz := Nat.le_self_pow (by decide : 2 ≠ 0) z
    have hzlt : z < 2 := by
      interval_cases x <;> norm_num at hn <;> omega
    interval_cases x <;> interval_cases z <;> norm_num at *
  have hx : x ≠ 0 := by
    intro hzero
    have := Nat.le_self_pow hy 3
    simp [hzero] at hn
    omega
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨_, a, ha, hz, he⟩ :=
    prime_pair_pow_sub_pow_eq_sq_iff.constraints_of_pow_sub_pow
      Nat.prime_two (by decide : 3 ≠ 2) (by decide) (by decide) hx hy hn
  rw [← pow_succ', eq_comm] at he
  obtain ⟨rfl, ha'⟩ := three_pow_add_one hy he
  obtain rfl : a = 1 := by omega
  obtain rfl : x = 2 := ha
  norm_num at hz ⊢
  omega

private lemma power_two_factors {r s n : ℕ} (h : r * s = 2 ^ n) (hrs : r < s)
    (hodd : (r + s) % 2 = 1) : r = 1 ∧ s = 2 ^ n := by
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ h)
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ h)
  have hne : b ≠ 0 := by
    intro hzero
    have : 0 < r := by rw [ha]; positivity
    simp [hzero] at hb
    omega
  have hzero : a = 0 := by
    by_contra hn
    have h₁ := two_pow_even_mod hn
    have h₂ := two_pow_even_mod hne
    omega
  have hr : r = 1 := by simpa [hzero] using ha
  exact ⟨hr, by simpa [hr] using h⟩

private lemma three_sub {x y z : ℕ} (h : -(2 : ℤ) ^ x + 3 ^ y = (z : ℤ) ^ 2) :
    (x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 1, 1) ∨ (x, y, z) = (1, 3, 5) ∨
      (x, y, z) = (3, 2, 1) ∨ (x, y, z) = (5, 4, 7) := by
  have hn : (3 : ℕ) ^ y = 2 ^ x + z ^ 2 := by
    exact_mod_cast (show (3 : ℤ) ^ y = 2 ^ x + (z : ℤ) ^ 2 by linarith only [h])
  by_cases hy : y = 0
  · subst y
    have hx : x = 0 := by
      by_contra hx
      have := Nat.le_self_pow hx 2
      simp at hn
      omega
    simp [hx] at hn ⊢
    omega
  by_cases hx : x = 0
  · subst x
    simp only [pow_zero] at hn
    obtain rfl := prime_pair_pow_sub_pow_eq_sq_iff.eq_one_of_pow_eq_one_add_sq
      (by decide : Odd (3 : ℕ)) (by decide) hy hn
    norm_num at hn
    have hm := sq_mod_eight z
    rw [show z ^ 2 = 2 by omega] at hm
    split at hm
    · omega
    · split at hm <;> omega
  by_cases hx1 : x = 1
  · subst x
    rcases (three_pow_eq_sq_add_two_iff y z).mp (by simpa [add_comm] using hn) with h | h
    · simp only [Prod.mk.injEq] at h
      simp [h.1, h.2]
    · simp only [Prod.mk.injEq] at h
      simp [h.1, h.2]
  have h4 : 4 ∣ (2 : ℕ) ^ x := pow_dvd_pow 2 (show 2 ≤ x by omega)
  have hm := three_mod_eight y
  have hzmod := sq_mod_eight z
  have hzodd : z % 2 = 1 := by
    have := three_odd y
    split at hzmod
    · assumption
    · split at hzmod <;> omega
  rw [ite_eq_left hzodd] at hzmod
  have hy_even : y % 2 = 0 := by
    by_contra hy_even
    rw [ite_eq_right hy_even] at hm
    omega
  obtain ⟨b, rfl⟩ : ∃ b, y = 2 * b := ⟨y / 2, by omega⟩
  rw [Nat.mul_comm 2 b, pow_mul] at hn
  have hlt : z < 3 ^ b := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    have : 0 < (2 : ℕ) ^ x := by positivity
    omega
  -- The half-sum and half-difference of the two odd square roots have opposite parity.
  have hodd := three_odd b
  obtain ⟨r, hr⟩ : ∃ r, 3 ^ b = z + 2 * r := ⟨(3 ^ b - z) / 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 2 := ⟨x - 2, by omega⟩
  have hf : r * (r + z) = 2 ^ n := by
    rw [hr, pow_add] at hn
    nlinarith only [hn]
  have ⟨hr1, hs⟩ := power_two_factors hf (by omega) (by omega)
  have he : 2 ^ n + 1 = 3 ^ b := by omega
  rcases two_pow_add_one he with h | h <;>
    simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    norm_num at hr ⊢ <;> omega

private lemma strip_even_power (n z : ℕ) (t : ℤ) (h : (2 : ℤ) ^ (2 * n) * t = (z : ℤ) ^ 2) :
    ∃ w : ℕ, z = 2 ^ n * w ∧ t = (w : ℤ) ^ 2 := by
  induction n generalizing z with
  | zero => exact ⟨z, by simp, by simpa using h⟩
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add] at h
    have he : (z : ℤ) ^ 2 % 2 = 0 := by
      rw [← h]
      norm_num [Int.mul_emod]
    have hs := sq_mod_eight z
    have hz2 : z % 2 = 0 := by
      by_contra hz
      have hz' : z % 2 = 1 := by omega
      rw [ite_eq_left hz'] at hs
      have he' : (z ^ 2 : ℕ) % 2 = 0 := by exact_mod_cast he
      omega
    obtain ⟨v, rfl⟩ : ∃ v, z = 2 * v := ⟨z / 2, by omega⟩
    push_cast at h
    obtain ⟨w, hw, ht⟩ := ih v (by nlinarith only [h])
    exact ⟨w, by rw [hw, pow_succ']; ac_rfl, ht⟩

private lemma strip_power_of_two {e z : ℕ} {t : ℤ} (ht : t % 2 = 1)
    (h : (2 : ℤ) ^ e * t = (z : ℤ) ^ 2) :
    ∃ n w : ℕ, e = 2 * n ∧ z = 2 ^ n * w ∧ t = (w : ℤ) ^ 2 := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' e
  · obtain ⟨w, hz, hw⟩ := strip_even_power n z t h
    exact ⟨n, w, rfl, hz, hw⟩
  · rw [pow_succ, mul_assoc] at h
    obtain ⟨w, _, hw⟩ := strip_even_power n z (2 * t) h
    have hw' : (w ^ 2 : ℕ) % 4 = 2 := by
      have : (w : ℤ) ^ 2 % 4 = 2 := by rw [← hw]; omega
      exact_mod_cast this
    have hs := sq_mod_eight w
    split at hs
    · omega
    · split at hs <;> omega

private lemma odd_residual {d y : ℕ} (hd : d ≠ 0) :
    ((2 : ℤ) ^ d + 3 ^ y) % 2 = 1 ∧ ((2 : ℤ) ^ d - 3 ^ y) % 2 = 1 ∧
      (-(2 : ℤ) ^ d + 3 ^ y) % 2 = 1 ∧ (1 + 2 ^ d * 3 ^ y : ℤ) % 2 = 1 ∧
      (-1 + 2 ^ d * 3 ^ y : ℤ) % 2 = 1 := by
  have h₂ : (2 : ℤ) ^ d % 2 = 0 := by exact_mod_cast two_pow_even_mod hd
  have h₃ : (3 : ℤ) ^ y % 2 = 1 := by exact_mod_cast three_odd y
  have hmul : ((2 : ℤ) ^ d * 3 ^ y) % 2 = 0 := by rw [Int.mul_emod, h₂]; simp
  omega

private lemma six_pow (y : ℕ) : (6 : ℤ) ^ y = 2 ^ y * 3 ^ y := by
  rw [← mul_pow]
  norm_num

private lemma three_two_factors {r s n y : ℕ} (hcop : r.Coprime s) (hodd : Odd r)
    (h : r * s = 2 ^ n * 3 ^ y) :
    (r = 1 ∧ s = 2 ^ n * 3 ^ y) ∨ (r = 3 ^ y ∧ s = 2 ^ n) := by
  have hdr : r ∣ 2 ^ n * 3 ^ y := ⟨s, h.symm⟩
  have hdr' : r ∣ 3 ^ y := (hodd.coprime_two_right.pow_right n).dvd_of_dvd_mul_left hdr
  obtain ⟨a, _, hra⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdr'
  by_cases ha0 : a = 0
  · have hr : r = 1 := by simpa [ha0] using hra
    exact Or.inl ⟨hr, by simpa [hr] using h⟩
  · have hd : 3 ∣ r := hra ▸ dvd_pow_self 3 ha0
    have h3s : ¬3 ∣ s := fun hs => by
      have hh := Nat.dvd_gcd hd hs
      rw [hcop.gcd_eq_one] at hh
      exact (by decide : ¬3 ∣ (1 : ℕ)) hh
    have hs : s.Coprime (3 ^ y) :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr h3s).symm).pow_right y
    have hds : s ∣ 2 ^ n :=
      hs.dvd_of_dvd_mul_right (Dvd.intro_left _ h)
    have hrp : r.Coprime (2 ^ n) := hodd.coprime_two_right.pow_right n
    have hd₂ : 2 ^ n ∣ s := hrp.symm.dvd_of_dvd_mul_left (h.symm ▸ dvd_mul_right _ _)
    have hse := Nat.dvd_antisymm hds hd₂
    rw [hse, Nat.mul_comm (2 ^ n) (3 ^ y)] at h
    exact Or.inr ⟨Nat.eq_of_mul_eq_mul_right (show 0 < (2 : ℕ) ^ n by positivity) h, hse⟩

private lemma add_six_small {d y w : ℕ} (hd : d ≠ 0) (hy : d ≤ y)
    (h : 1 + 2 ^ d * 3 ^ y = w ^ 2) : False := by
  have hm := three_odd y
  have h₂ := two_pow_even_mod hd
  have he : (2 ^ d * 3 ^ y : ℕ) % 2 = 0 := by rw [Nat.mul_mod, h₂]; simp
  have hs := sq_mod_eight w
  have hw : w % 2 = 1 := by
    split at hs
    · assumption
    · split at hs <;> omega
  rw [ite_eq_left hw] at hs
  have hd3 : 3 ≤ d := by
    by_contra! hh
    interval_cases d <;> norm_num at h <;> omega
  obtain ⟨t, rfl⟩ : ∃ t, w = 2 * t + 1 := ⟨w / 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  rw [pow_add] at h
  have hf : t * (t + 1) = 2 ^ n * 3 ^ y := by nlinarith only [h]
  have hbig : 9 ≤ (2 : ℕ) ^ n * 3 ^ y := by
    have h₉ : 9 ≤ (3 : ℕ) ^ y := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega : 2 ≤ y)
    have hp : 0 < (2 : ℕ) ^ n := by positivity
    simpa using Nat.mul_le_mul (show 1 ≤ (2 : ℕ) ^ n by omega) h₉
  have ht1 : 1 < t := by
    by_contra! ht1
    interval_cases t <;> omega
  -- The consecutive factors must carry the powers of two and three separately.
  have hcop : t.Coprime (t + 1) := by simp
  rcases Nat.even_or_odd t with ht | ht
  · rcases three_two_factors hcop.symm ht.add_one (by simpa [mul_comm] using hf) with h | h
    · omega
    · have hh : (2 : ℕ) ^ n + 1 = 3 ^ y := by omega
      rcases two_pow_add_one hh with h | h <;>
        simp only [Prod.mk.injEq] at h <;> omega
  · rcases three_two_factors hcop ht hf with h | h
    · omega
    · have hh : (3 : ℕ) ^ y + 1 = 2 ^ n := by omega
      have := three_pow_add_one (by omega) hh
      omega

private lemma sq_mod_sixteen_ne_eight (w : ℕ) : w ^ 2 % 16 ≠ 8 := by
  have := Nat.mod_lt w (by decide : 0 < 16)
  rw [Nat.pow_mod]
  interval_cases w % 16 <;> decide

private lemma add_six_equal {y z : ℕ}
    (h : (2 : ℤ) ^ y * (1 + 3 ^ y) = (z : ℤ) ^ 2) : False := by
  have hm := three_mod_eight y
  obtain ⟨b, hb | hb⟩ := Nat.even_or_odd' y
  · have hh : (2 : ℤ) ^ (2 * b) * (1 + 3 ^ y) = (z : ℤ) ^ 2 := by rwa [← hb]
    obtain ⟨w, _, hw⟩ := strip_even_power b z _ hh
    have hn : (1 + 3 ^ y : ℕ) = w ^ 2 := by exact_mod_cast hw
    rw [ite_eq_left (by omega)] at hm
    have hs := sq_mod_eight w
    split at hs
    · omega
    · split at hs <;> omega
  · have hh : (2 : ℤ) ^ (2 * b) * (2 * (1 + 3 ^ y)) = (z : ℤ) ^ 2 := by
      rwa [← mul_assoc, ← pow_succ, ← hb]
    obtain ⟨w, _, hw⟩ := strip_even_power b z _ hh
    have hn : (2 * (1 + 3 ^ y) : ℕ) = w ^ 2 := by exact_mod_cast hw
    rw [ite_eq_right (by omega)] at hm
    exact sq_mod_sixteen_ne_eight w (by omega)

private lemma add_six {x y z : ℕ} (h : (2 : ℤ) ^ x + 6 ^ y = (z : ℤ) ^ 2) :
    (x, y, z) = (3, 0, 3) ∨ (x, y, z) = (6, 2, 10) := by
  by_cases hy : y = 0
  · subst y
    have hh : (2 : ℤ) ^ x + 3 ^ (0 : ℕ) = (z : ℤ) ^ 2 := by simpa using h
    simpa using add_three hh
  rw [six_pow] at h
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
    rw [pow_add (2 : ℤ), mul_assoc, ← mul_one_add] at h
    obtain ⟨_, w, _, _, hw⟩ := strip_power_of_two
      (odd_residual (y := x + d) (by omega : d ≠ 0)).2.2.2.1 h
    exact (add_six_small (d := d) (y := x + d) (w := w)
      (by omega) (by omega) (by exact_mod_cast hw)).elim
  · rw [← mul_one_add] at h
    exact (add_six_equal h).elim
  · obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by omega⟩
    rw [pow_add, ← mul_add] at h
    obtain ⟨b, w, hb, hz, hw⟩ := strip_power_of_two
      (odd_residual (y := y) (by omega : d ≠ 0)).1 h
    rcases add_three hw with hs | hs | hs <;> simp only [Prod.mk.injEq] at hs
    · omega
    · omega
    · obtain ⟨rfl, rfl, rfl⟩ := hs
      obtain rfl : b = 1 := by omega
      norm_num at hz ⊢
      exact hz

private lemma sub_six {x y z : ℕ} (h : (2 : ℤ) ^ x - 6 ^ y = (z : ℤ) ^ 2) :
    (x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 0, 1) := by
  by_cases hy : y = 0
  · subst y
    have hh : (2 : ℤ) ^ x - 3 ^ (0 : ℕ) = (z : ℤ) ^ 2 := by simpa using h
    simpa using sub_three hh
  rw [six_pow] at h
  by_cases hxy : x ≤ y
  · have hp : (2 : ℤ) ^ x ≤ 2 ^ y := pow_le_pow_right₀ (by norm_num) hxy
    have h₃ : (1 : ℤ) < 3 ^ y := one_lt_pow₀ (by norm_num) hy
    have h₂ : (0 : ℤ) < 2 ^ y := by positivity
    nlinarith only [h, hp, sq_nonneg (z : ℤ), mul_pos h₂ (sub_pos.mpr h₃)]
  obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by omega⟩
  rw [pow_add, ← mul_sub] at h
  obtain ⟨b, w, hb, _, hw⟩ := strip_power_of_two
    (odd_residual (y := y) (by omega : d ≠ 0)).2.1 h
  rcases sub_three hw with hs | hs | hs <;> simp only [Prod.mk.injEq] at hs <;> omega

private lemma six_sub_small {x d w : ℕ} (hx : x % 2 = 0) (hd : d ≠ 0)
    (h : (2 : ℤ) ^ d * 3 ^ (x + d) - 1 = (w : ℤ) ^ 2) : False := by
  have hn : (2 : ℕ) ^ d * 3 ^ (x + d) = w ^ 2 + 1 := by
    exact_mod_cast (show (2 : ℤ) ^ d * 3 ^ (x + d) = (w : ℤ) ^ 2 + 1 by linarith only [h])
  have hs := sq_mod_eight w
  by_cases hd1 : d = 1
  · subst d
    have hm := three_mod_eight (x + 1)
    rw [ite_eq_right (by omega)] at hm
    simp only [pow_one] at hn
    split at hs
    · omega
    · split at hs <;> omega
  · have he : 4 ∣ (2 : ℕ) ^ d * 3 ^ (x + d) :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ d by omega)) _
    split at hs
    · omega
    · split at hs <;> omega

private lemma six_sub_equal {y z : ℕ} (hy : y ≠ 0)
    (h : (2 : ℤ) ^ y * (3 ^ y - 1) = (z : ℤ) ^ 2) :
    (y, z) = (1, 2) ∨ (y, z) = (5, 88) := by
  obtain ⟨b, hb | hb⟩ := Nat.even_or_odd' y
  · have hh : (2 : ℤ) ^ (2 * b) * (3 ^ y - 1) = (z : ℤ) ^ 2 := by rwa [← hb]
    obtain ⟨w, _, hw⟩ := strip_even_power b z _ hh
    have hn : (3 : ℕ) ^ y = w ^ 2 + 1 := by
      exact_mod_cast (show (3 : ℤ) ^ y = (w : ℤ) ^ 2 + 1 by linarith only [hw])
    rw [hb, Nat.mul_comm 2 b, pow_mul] at hn
    have hlt : w < 3 ^ b := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle 2
      omega
    have hle := Nat.pow_le_pow_left (show w + 1 ≤ 3 ^ b by omega) 2
    have hbig : 3 ≤ 3 ^ b := Nat.le_self_pow (by omega) 3
    exfalso
    have hw0 : w = 0 := by nlinarith only [hn, hle]
    have hsq := Nat.pow_le_pow_left hbig 2
    simp [hw0] at hn
    omega
  · have hh : (2 : ℤ) ^ (2 * b) * (2 * (3 ^ y - 1)) = (z : ℤ) ^ 2 := by
      rwa [← mul_assoc, ← pow_succ, ← hb]
    obtain ⟨w, hz, hw⟩ := strip_even_power b z _ hh
    have hn : (2 : ℕ) * 3 ^ y = w ^ 2 + 2 := by
      exact_mod_cast (show (2 : ℤ) * 3 ^ y = (w : ℤ) ^ 2 + 2 by linarith only [hw])
    have hs := sq_mod_eight w
    have he : w % 2 = 0 := by
      by_contra hodd
      rw [ite_eq_left (by omega)] at hs
      omega
    obtain ⟨t, rfl⟩ : ∃ t, w = 2 * t := ⟨w / 2, by omega⟩
    have ht : 2 * t ^ 2 + 1 = 3 ^ y := by nlinarith only [hn]
    rcases (two_mul_sq_add_one_eq_three_pow_iff t y).mp ht with ha | ha | ha | ha <;>
      simp only [Prod.mk.injEq] at ha
    · omega
    · obtain ⟨rfl, rfl⟩ := ha
      obtain rfl : b = 0 := by omega
      norm_num at hz ⊢
      exact hz
    · omega
    · obtain ⟨rfl, rfl⟩ := ha
      obtain rfl : b = 2 := by omega
      norm_num at hz ⊢
      exact hz

private lemma six_sub {x y z : ℕ} (h : -(2 : ℤ) ^ x + 6 ^ y = (z : ℤ) ^ 2) :
    (x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 1, 2) ∨ (x, y, z) = (5, 2, 2) ∨
      (x, y, z) = (9, 4, 28) ∨ (x, y, z) = (5, 5, 88) := by
  by_cases hy : y = 0
  · subst y
    have hh : -(2 : ℤ) ^ x + 3 ^ (0 : ℕ) = (z : ℤ) ^ 2 := by simpa using h
    simpa using three_sub hh
  rw [six_pow] at h
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
    have hh : (2 : ℤ) ^ x * (-1 + 2 ^ d * 3 ^ (x + d)) = (z : ℤ) ^ 2 := by
      rw [pow_add (2 : ℤ)] at h
      linear_combination h
    obtain ⟨b, w, hb, _, hw⟩ := strip_power_of_two
      (odd_residual (y := x + d) (by omega : d ≠ 0)).2.2.2.2 hh
    exact (six_sub_small (x := x) (d := d) (w := w)
      (by omega) (by omega) (by linarith only [hw])).elim
  · have hh : (2 : ℤ) ^ x * (3 ^ x - 1) = (z : ℤ) ^ 2 := by linear_combination h
    rcases six_sub_equal hy hh with hs | hs <;>
      simp only [Prod.mk.injEq] at hs <;> simp [hs.1, hs.2]
  · obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by omega⟩
    rw [pow_add, ← mul_neg, ← mul_add] at h
    obtain ⟨b, w, hb, hz, hw⟩ := strip_power_of_two
      (odd_residual (y := y) (by omega : d ≠ 0)).2.2.1 h
    rcases three_sub hw with hs | hs | hs | hs | hs <;> simp only [Prod.mk.injEq] at hs
    · omega
    · omega
    · omega
    · obtain ⟨rfl, rfl, rfl⟩ := hs
      obtain rfl : b = 1 := by omega
      norm_num at hz ⊢
      exact hz
    · obtain ⟨rfl, rfl, rfl⟩ := hs
      obtain rfl : b = 2 := by omega
      norm_num at hz ⊢
      exact hz

end Helpers

@[expose] public section

/-- **The exponential equations for the prime pair (2, 3).** The six equations
$(-1)^\alpha 2^x + (-1)^\beta (2^k \cdot 3)^y = z^2$ with $\alpha, \beta, k \in \{0, 1\}$ and
$\alpha\beta = 0$ have exactly the following solutions in natural numbers $x, y, z$, where the
equations are read in the integers. The equation $2^x + 3^y = z^2$ holds if and only if
$(x, y, z)$ is $(0, 1, 2)$, $(3, 0, 3)$ or $(4, 2, 5)$. The equation $2^x - 3^y = z^2$ holds if
and only if $(x, y, z)$ is $(0, 0, 0)$, $(1, 0, 1)$ or $(2, 1, 1)$. The equation
$-2^x + 3^y = z^2$ holds if and only if $(x, y, z)$ is $(0, 0, 0)$, $(1, 1, 1)$, $(1, 3, 5)$,
$(3, 2, 1)$ or $(5, 4, 7)$. The equation $2^x + 6^y = z^2$ holds if and only if $(x, y, z)$ is
$(3, 0, 3)$ or $(6, 2, 10)$. The equation $2^x - 6^y = z^2$ holds if and only if $(x, y, z)$ is
$(0, 0, 0)$ or $(1, 0, 1)$. The equation $-2^x + 6^y = z^2$ holds if and only if $(x, y, z)$ is
$(0, 0, 0)$, $(1, 1, 2)$, $(5, 2, 2)$, $(9, 4, 28)$ or $(5, 5, 88)$.

Source: Jing Zhang and Yuan Li, *On the Equation (-1)^α p^x + (-1)^β (2^k(2p - 1))^y = z^2 for
Prime Pairs (p, 2p - 1)*, INTEGERS 24 (2024), Article A64, Theorem 10. -/
public theorem two_pow_three_pow_six_pow_eq_sq_solutions :
    (∀ x y z : ℕ, (2 : ℤ) ^ x + 3 ^ y = (z : ℤ) ^ 2 ↔
      (x, y, z) = (0, 1, 2) ∨ (x, y, z) = (3, 0, 3) ∨ (x, y, z) = (4, 2, 5)) ∧
    (∀ x y z : ℕ, (2 : ℤ) ^ x - 3 ^ y = (z : ℤ) ^ 2 ↔
      (x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 0, 1) ∨ (x, y, z) = (2, 1, 1)) ∧
    (∀ x y z : ℕ, -(2 : ℤ) ^ x + 3 ^ y = (z : ℤ) ^ 2 ↔
      (x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 1, 1) ∨ (x, y, z) = (1, 3, 5) ∨
        (x, y, z) = (3, 2, 1) ∨ (x, y, z) = (5, 4, 7)) ∧
    (∀ x y z : ℕ, (2 : ℤ) ^ x + 6 ^ y = (z : ℤ) ^ 2 ↔
      (x, y, z) = (3, 0, 3) ∨ (x, y, z) = (6, 2, 10)) ∧
    (∀ x y z : ℕ, (2 : ℤ) ^ x - 6 ^ y = (z : ℤ) ^ 2 ↔
      (x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 0, 1)) ∧
    (∀ x y z : ℕ, -(2 : ℤ) ^ x + 6 ^ y = (z : ℤ) ^ 2 ↔
      (x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 1, 2) ∨ (x, y, z) = (5, 2, 2) ∨
        (x, y, z) = (9, 4, 28) ∨ (x, y, z) = (5, 5, 88))
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    exact ⟨add_three, by rintro (h | h | h) <;> cases h <;> decide⟩
  · intro x y z
    exact ⟨sub_three, by rintro (h | h | h) <;> cases h <;> decide⟩
  · intro x y z
    exact ⟨three_sub, by rintro (h | h | h | h | h) <;> cases h <;> decide⟩
  · intro x y z
    exact ⟨add_six, by rintro (h | h) <;> cases h <;> decide⟩
  · intro x y z
    exact ⟨sub_six, by rintro (h | h) <;> cases h <;> decide⟩
  · intro x y z
    exact ⟨six_sub, by rintro (h | h | h | h | h) <;> cases h <;> decide⟩

end

end MetaMathlibExt
