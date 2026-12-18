/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Rat.Defs
public import MathlibExt.NumberTheory.PrimitivePrimeDivisorPowAddOne
public import MathlibExt.NumberTheory.PrimitivePrimeDivisorPowSubOne
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryFortyOne
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryDivisorParity
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfect
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfectFactorizationTwoNeSixOfBiunitaryTriperfect
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfectNotFiveDvdOfFactorizationTwoEqFour
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfectExistsPrimeGeFiveDvdSigmaBiunitaryPrimePow
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfectEq2160OfFactorizationTwoEqFour
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryPrimeDivisorGeSeven
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryDivisorPowerOfTwo

import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfect
import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfectNotFiveDvdOfFactorizationTwoEqFour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Biunitary triperfect multiples of 27

`MetaMathlibExt.sigmaBiunitary_eq_three_mul_iff_of_twentySeven_dvd` characterizes these
multiples by comparing the normalized divisor sums of their prime powers.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Finset

private def R (n p : ℕ) : ℚ :=
  (sigmaBiunitary (p ^ n.factorization p) : ℚ) / (p : ℚ) ^ n.factorization p

variable {n : ℕ} (hn : 0 < n) (hs : sigmaBiunitary n = 3 * n)

include hn hs

private theorem excludeFive (he : 7 ≤ n.factorization 2) (hf : 5 ≤ n.factorization 3) :
    ¬ 5 ∣ n := by
  have h3 := sigmaBiunitary_three_ratio (n.factorization 3) (by omega) (by omega)
  have h2 : (495 / 256 : ℚ) ≤ (sigmaBiunitary (2 ^ n.factorization 2) : ℚ) /
      (2 : ℚ) ^ n.factorization 2 := by
    have h := (sigmaBiunitary_prime_pow_div_ge_of_two_mul_sub_one_le 2 4 _
      Nat.prime_two (by decide) (by simpa using he)).1
    rw [sigmaBiunitary_prime_pow_eq_mul_sum Nat.prime_two _ (by decide)] at h
    norm_num [Finset.sum_range_succ] at h ⊢
    exact h
  have bound := sigmaBiunitary_ratio_list_bound n hn.ne' hs
  have h5p : Nat.Prime 5 := by decide
  have h13p : Nat.Prime 13 := by decide
  have h17p : Nat.Prime 17 := by decide
  have force {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
      (hd : q ∣ sigmaBiunitary (p ^ n.factorization p)) : q ∣ n :=
    prime_dvd_of_sigmaBiunitary_prime_pow n p q hn.ne' hs hp hq hq3 hd
  intro hd
  have he5 : n.factorization 5 = 2 := by
    by_contra hne
    have h5pos := h5p.factorization_pos_of_dvd hn.ne' hd
    have h5 := (sigmaBiunitary_prime_pow_div_ge 5 _ h5p h5pos).2.1 hne
    have h := bound [(2, 495 / 256), (3, 1066 / 729), (5, 6 / 5)]
      (by decide) (by decide) (by norm_num [List.mem_cons]) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact h2
        · exact h3
        · convert h5 using 1; norm_num)
    norm_num at h
  have hσ5 : sigmaBiunitary (5 ^ n.factorization 5) = 26 := by
    rw [he5, show (5 : ℕ) ^ 2 = 25 by decide, sigmaBiunitary_twentyFive]
  have h5 : (sigmaBiunitary (5 ^ n.factorization 5) : ℚ) /
      (5 : ℚ) ^ n.factorization 5 = 26 / 25 := by
    rw [hσ5, he5]
    norm_num
  have he13 : n.factorization 13 = 2 := by
    by_contra hne
    have h13pos := h13p.factorization_pos_of_dvd hn.ne' <|
      force h5p h13p (by decide) (by rw [hσ5]; decide)
    have h13 := (sigmaBiunitary_prime_pow_div_ge 13 _ h13p h13pos).2.1 hne
    have h := bound [(2, 495 / 256), (3, 1066 / 729), (5, 26 / 25), (13, 14 / 13)]
      (by decide) (by decide) (by norm_num [List.mem_cons]) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact h2
        · exact h3
        · exact h5.ge
        · convert h13 using 1; norm_num)
    norm_num at h
  have hσ13 : sigmaBiunitary (13 ^ n.factorization 13) = 170 := by
    rw [he13, show (13 : ℕ) ^ 2 = 169 by decide, sigmaBiunitary_oneSixtyNine]
  have h13 : (sigmaBiunitary (13 ^ n.factorization 13) : ℚ) /
      (13 : ℚ) ^ n.factorization 13 = 170 / 169 := by
    rw [hσ13, he13]
    norm_num
  have he17 : n.factorization 17 = 2 := by
    by_contra hne
    have h17pos := h17p.factorization_pos_of_dvd hn.ne' <|
      force h13p h17p (by decide) (by rw [hσ13]; decide)
    have h17 := (sigmaBiunitary_prime_pow_div_ge 17 _ h17p h17pos).2.1 hne
    have h := bound [(2, 495 / 256), (3, 1066 / 729), (5, 26 / 25), (13, 170 / 169),
      (17, 18 / 17)]
      (by decide) (by decide) (by norm_num [List.mem_cons]) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact h2
        · exact h3
        · exact h5.ge
        · exact h13.ge
        · convert h17 using 1; norm_num)
    norm_num at h
  have divides := sigmaBiunitary_divisibility_list n hn.ne'
  have hdiv : 5 ∣ sigmaBiunitary (2 ^ n.factorization 2) := by
    by_cases h9 : 9 ≤ n.factorization 2
    · have h := (sigmaBiunitary_prime_pow_div_ge_of_two_mul_sub_one_le 2 5 _
        Nat.prime_two (by decide) (by simpa using h9)).1
      rw [sigmaBiunitary_prime_pow_eq_mul_sum Nat.prime_two _ (by decide)] at h
      have h' : (2015 / 1024 : ℚ) ≤ R n 2 := by
        unfold R
        norm_num [sum_range_succ] at h ⊢
        exact h
      have bad := bound [(2, 2015 / 1024), (3, 1066 / 729), (5, 26 / 25), (13, 170 / 169)]
        (by decide) (by decide) (by norm_num [List.mem_cons]) (by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact h'
          · exact h3
          · exact h5.ge
          · exact h13.ge)
      norm_num at bad
    rcases (by omega : n.factorization 2 = 7 ∨ n.factorization 2 = 8) with h | h <;>
      rw [h, sigmaBiunitary_prime_pow_eq_mul_sum Nat.prime_two _ (by decide)] <;>
      norm_num [sum_range_succ]
  have hσ17 : sigmaBiunitary (17 ^ n.factorization 17) = 290 := by
    rw [he17, sigmaBiunitary_prime_pow_eq_mul_sum h17p _ (by decide)]
    norm_num [Finset.sum_range_succ]
  have h : 125 ∣ sigmaBiunitary n := by
    simpa using divides [(2, 5), (13, 5), (17, 5)] (by decide) (by decide) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hdiv
      · rw [hσ13]
        decide
      · rw [hσ17]
        decide)
  have hd : 125 ∣ n := (by decide : Nat.Coprime 125 3).dvd_of_dvd_mul_left (hs ▸ h)
  have hle := (h5p.pow_dvd_iff_le_factorization (k := 3) hn.ne').mp hd
  omega

omit hn hs

-- The contribution at p is at least 1 + 1 / weight. Only exponent two
-- omits the term just below the highest power.
private def weight (n p : ℕ) := if n.factorization p = 2 then p ^ 2 else p

include hn hs

private theorem weightBound {p : ℕ} (hp : p.Prime) (hp4 : 5 ≤ p) (hd : p ∣ n) :
    5 ≤ weight n p ∧ R n 2 * R n 3 * (1 + 1 / (weight n p : ℚ)) ≤ 3 := by
  have h := sigmaBiunitary_prime_pow_div_ge p _ hp (hp.factorization_pos_of_dvd hn.ne' hd)
  have hw : 1 + 1 / (weight n p : ℚ) ≤ R n p := by
    unfold weight
    split
    · push_cast
      exact h.1
    · exact h.2.1 ‹_›
  constructor
  · unfold weight
    split <;> nlinarith
  have hle := sigmaBiunitary_ratio_list_bound n hn.ne' hs
    [(2, R n 2), (3, R n 3), (p, 1 + 1 / (weight n p : ℚ))]
    (by simp; omega) (by simp [hp, Nat.prime_two, Nat.prime_three])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl) <;> dsimp [R] <;> positivity)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl)
        · exact le_rfl
        · exact le_rfl
        · exact hw)
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    using hle

private theorem noSquare {p : ℕ} (hp : p.Prime) (h5 : ¬ 5 ∣ n) (hd : 5 ∣ p ^ 2 + 1) :
    weight n p = p := by
  unfold weight
  split
  · rename_i h
    exact (h5 (prime_dvd_of_sigmaBiunitary_prime_pow n p 5 hn.ne' hs hp
      Nat.prime_five (by decide) (by rwa [h, sigmaBiunitary_prime_pow_two p hp]))).elim
  · rfl

omit hn hs

private theorem powMod (p k : ℕ) (hp : p ^ 4 % 5 = 1) (r : ℕ) (h : k = 4 * (k / 4) + r) :
    p ^ k % 5 = p ^ r % 5 := by
  have hm : p ^ 4 ≡ 1 [MOD 5] := hp
  change p ^ k ≡ p ^ r [MOD 5]
  simpa only [← pow_mul, ← pow_add, ← h, one_pow, one_mul] using
    (hm.pow (k / 4)).mul_right (p ^ r)

include hn hs

private theorem threeWeight (hf : 5 ≤ n.factorization 3) (h5 : ¬ 5 ∣ n) :
    ∃ d : ℕ, 5 ≤ d ∧ R n 2 * R n 3 * (1 + 1 / (d : ℚ)) ≤ 3 ∧
      3 / 2 ≤ R n 3 * (1 + 3 / (8 * (d : ℚ))) := by
  let f := n.factorization 3
  let t := f / 2 + 1
  let a := 1 - f % 2
  have ha : a ≤ 1 := by unfold a; omega
  have ht : f + 1 + a = 2 * t := by unfold a t; omega
  change 5 ≤ f at hf
  have force {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p) (hd : p ∣ sigmaBiunitary (3 ^ f)) :=
    prime_dvd_of_sigmaBiunitary_prime_pow n 3 p hn.ne' hs Nat.prime_three hp (by omega) hd
  let y := 3 ^ (t - a)
  have hy : 9 ≤ y := by
    exact pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ)) (show 2 ≤ t - a by omega)
  obtain ⟨p, hp, hl, hd, hb⟩ : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ sigmaBiunitary (3 ^ f) ∧
      (2 * weight n p ≤ y - 1 ∨ a = 0 ∧ 4 * weight n p ≤ (y - 1) ^ 2) := by
    rcases sigmaBiunitary_three_pow_cases f t a ha ht hf with
      ⟨ha0, p, hp, hd, hl, hb⟩ | ⟨h, -⟩ | ⟨p, hp, hd, hl, hb⟩ | ⟨ht4, ha1, hp⟩
    · refine ⟨p, hp, by omega, hd, .inr ⟨ha0, ?_⟩⟩
      simp only [y, ha0, Nat.sub_zero, weight]
      have h := Nat.pow_le_pow_left (show 2 * p ≤ 3 ^ t - 1 by omega) 2
      split <;> nlinarith [hp.two_le]
    · exact (h5 (force Nat.prime_five le_rfl h)).elim
    · refine ⟨p, hp, by omega, hd, .inl ?_⟩
      unfold weight y
      split <;> nlinarith [show 2 * p ^ 2 ≤ 3 ^ (t - a) - 1 by omega]
    · let p := (3 ^ (t - 1) - 1) / 2
      have hyp : y = 2 * p + 1 := by
        unfold y p
        rw [ha1]
        have h := two_mul_three_pow_sub_one_div (t - 1)
        rw [show y = 3 ^ (t - 1) by simp [y, ha1]] at hy
        omega
      refine ⟨p, hp, ?_, ?_, .inl ?_⟩
      · have := hp.two_le
        change 2 ≤ p at this
        have h27 : 27 ≤ y := pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ))
          (show 3 ≤ t - a by omega)
        omega
      · rw [sigmaBiunitary_three_pow_eq_mul f t a (by omega) ha ht, ha1]
        exact dvd_mul_left _ _
      · have hm : y % 5 = 2 := powMod 3 (t - a) (by decide) 3 (by omega)
        have hm' : p % 5 = 3 := by omega
        rw [noSquare hn hs hp h5 (by
          change 5 ∣ p ^ 2 + 1
          rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hm'])]
        omega
  obtain ⟨hw, hle⟩ := weightBound hn hs hp hl (force hp hl hd)
  refine ⟨weight n p, hw, hle, ?_⟩
  change 3 / 2 ≤ (sigmaBiunitary (3 ^ f) : ℚ) / 3 ^ f * _
  have hnat : 8 * weight n p * (3 * 3 ^ f) ≤
      (8 * weight n p + 3) * (2 * sigmaBiunitary (3 ^ f)) := by
    rw [three_formula f t a ha ht (by omega), ← pow_succ']
    have heq : 3 ^ (f + 1) = 3 ^ t * y := by
      rw [show f + 1 = t + (t - a) by omega, pow_add]
    rw [heq]
    change _ ≤ _ * ((3 ^ t + 1) * (y - 1))
    have hy' : y - 1 + 1 = y := by omega
    rcases (by omega : a = 0 ∨ a = 1) with h | h
    · have hty : 3 ^ t = y := by simp [y, h]
      rw [hty]
      have hbound : 4 * weight n p ≤ (y - 1) ^ 2 := by
        rcases hb with hb | hb
        · nlinarith
        · exact hb.2
      nlinarith [congrArg (fun z => z * (8 * weight n p + 3) * (y + 1)) hy']
    · have hty : 3 ^ t = 3 * y := by
        unfold y
        rw [← pow_succ', show t - a + 1 = t by omega]
      rw [hty]
      have hb' : 2 * weight n p ≤ y - 1 := by omega
      nlinarith [Nat.mul_le_mul_right y hb',
        congrArg (fun z => z * (8 * weight n p + 3) * (3 * y + 1)) hy']
  have hw' : (0 : ℚ) < weight n p := by exact_mod_cast (show 0 < weight n p by omega)
  field_simp
  linarith [show (8 : ℚ) * weight n p * (3 * 3 ^ f) ≤
      (8 * (weight n p : ℚ) + 3) * (2 * sigmaBiunitary (3 ^ f)) by exact_mod_cast hnat]

omit hn hs

private theorem oddMod (u : ℕ) (hu : u % 2 = 1) : 2 ^ u % 3 = 2 := by
  have h : 2 ^ 2 ≡ 1 [MOD 3] := by decide
  change 2 ^ u ≡ 2 [MOD 3]
  simpa only [← pow_mul, ← pow_succ, show 2 * (u / 2) + 1 = u by omega, one_pow,
    one_mul] using (h.pow (u / 2)).mul_right 2

include hn hs

private theorem twoWeight (he : 7 ≤ n.factorization 2) (h5 : ¬ 5 ∣ n) :
    ∃ d : ℕ, 5 ≤ d ∧ R n 2 * R n 3 * (1 + 1 / (d : ℚ)) ≤ 3 ∧
      2 ≤ R n 2 * (1 + 4 / (7 * (d : ℚ))) := by
  let e := n.factorization 2
  let k := (e + 1) / 2
  let t := e / 2 + 1
  change 7 ≤ e at he
  have hk : 4 ≤ k := by unfold k; omega
  have ht : t = k ∨ t = k + 1 := by unfold t k; omega
  let x := 2 ^ k
  have hx : 16 ≤ x := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hk
  have hform : sigmaBiunitary (2 ^ e) = (2 ^ t + 1) * (x - 1) := by
    rw [sigmaBiunitary_prime_pow_eq_mul_sum Nat.prime_two _ (by omega)]
    have h := geom_sum_mul_of_one_le (by decide : 1 ≤ (2 : ℕ)) k
    rw [show (2 : ℕ) - 1 = 1 by decide, mul_one] at h
    rw [show (e + 1) / 2 = k by rfl, h]
  have force {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p) (hd : p ∣ (2 ^ t + 1) * (x - 1)) :=
    prime_dvd_of_sigmaBiunitary_prime_pow n 2 p hn.ne' hs Nat.prime_two hp (by omega)
      (hform.symm ▸ hd : p ∣ sigmaBiunitary (2 ^ e))
  have hm : k % 4 ≠ 0 := by
    intro h
    have hx5 : x % 5 = 1 := powMod 2 k (by decide) 0 (by omega)
    exact h5 (force Nat.prime_five le_rfl (dvd_mul_of_dvd_right (by omega) _))
  have ht5 : t % 4 ≠ 2 := by
    intro h
    have hx5 : 2 ^ t % 5 = 4 := powMod 2 t (by decide) 2 (by omega)
    exact h5 (force Nat.prime_five le_rfl (dvd_mul_of_dvd_left (by omega) _))
  obtain ⟨p, hp, hl, hd, hb⟩ : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n ∧
      (t = k ∧ 9 * weight n p ≤ (x + 1) ^ 2 ∨ t = k + 1 ∧ weight n p ≤ x - 1) := by
    rcases ht with h | h
    · obtain ⟨p, hp, hmod⟩ := exists_primitivePrimeDivisor_pow_add_one 2 k (by decide)
        (by omega) (by omega) (by omega)
      have hl : 5 ≤ p := by
        have := hp.prime.two_le
        by_contra! hh
        rw [Nat.mod_eq_of_lt (by omega : p < 2 * k)] at hmod
        omega
      have hd : p ∣ x + 1 := by unfold x; exact_mod_cast hp.dvd
      have h3 : 3 ∣ x + 1 := by
        have hx3 : x % 3 = 2 := oddMod k (by omega)
        omega
      have hcop : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr (by
        intro h3p
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.prime).mp h3p
        omega)
      have hle := Nat.le_of_dvd (by omega : 0 < x + 1) (hcop.mul_dvd_of_dvd_of_dvd h3 hd)
      refine ⟨p, hp.prime, hl, force hp.prime hl (dvd_mul_of_dvd_left (h ▸ hd) _),
        .inl ⟨h, ?_⟩⟩
      unfold weight
      split <;> nlinarith [Nat.pow_le_pow_left hle 2]
    · let u := if k % 2 = 0 then k / 2 else k
      have hu : 3 ≤ u ∧ u % 2 = 1 ∧ (k = 2 * u ∨ k = u ∧ k % 4 = 3) := by
        unfold u
        split <;> omega
      let m := 2 ^ u - 1
      have h8 : 8 ≤ 2 ^ u := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hu.1
      have h7 : 7 ≤ m := by unfold m; omega
      have hmx : m ∣ x - 1 := by
        rcases hu.2.2 with hu' | hu'
        · unfold x m
          rw [hu', mul_comm 2 u, pow_mul]
          exact ⟨2 ^ u + 1, by
            have h1 : 2 ^ u - 1 + 1 = 2 ^ u := by omega
            have := Nat.sub_add_cancel (show 1 ≤ (2 ^ u) ^ 2 by nlinarith)
            nlinarith [congrArg (fun z => z * (2 ^ u + 1)) h1]⟩
        · simp [m, x, hu'.1]
      obtain ⟨p, hp, hd, hb⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ weight n p ≤ x - 1 := by
        by_cases hprime : m.Prime
        · refine ⟨m, hprime, dvd_refl _, ?_⟩
          rcases hu.2.2 with hu' | hu'
          · unfold x weight m
            rw [hu', mul_comm 2 u, pow_mul]
            have := Nat.sub_add_cancel (show 1 ≤ (2 ^ u) ^ 2 by nlinarith)
            split <;> nlinarith [show 2 ^ u - 1 + 1 = 2 ^ u by omega]
          · have hm5 : m % 5 = 2 := by
              have : 2 ^ u % 5 = 3 := powMod 2 u (by decide) 3 (by omega)
              unfold m
              omega
            rw [noSquare hn hs hprime h5 (by
              rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hm5])]
            exact Nat.le_of_dvd (by omega) hmx
        · have hp := Nat.minFac_prime (show m ≠ 1 by omega)
          refine ⟨m.minFac, hp, Nat.minFac_dvd m, ?_⟩
          apply le_trans _ (Nat.le_of_dvd (by omega) hmx)
          unfold weight
          split
          · exact Nat.minFac_sq_le_self (by omega) hprime
          · exact Nat.le_of_dvd (by omega) (Nat.minFac_dvd m)
      have hl : 5 ≤ p := by
        have h2 : 2 ∣ 2 ^ u := dvd_pow_self _ (by omega)
        have h3 := oddMod u hu.2.1
        have := hp.two_le
        have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
        unfold m at hd
        by_contra! hh
        rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl <;> omega
      exact ⟨p, hp, hl, force hp hl (dvd_mul_of_dvd_right (hd.trans hmx) _), .inr ⟨h, hb⟩⟩
  obtain ⟨hw, hle⟩ := weightBound hn hs hp hl hd
  refine ⟨weight n p, hw, hle, ?_⟩
  change 2 ≤ (sigmaBiunitary (2 ^ e) : ℚ) / 2 ^ e * _
  have hnat : 7 * weight n p * (2 * 2 ^ e) ≤ (7 * weight n p + 4) * sigmaBiunitary (2 ^ e) := by
    rw [hform, ← pow_succ', show e + 1 = t + k by unfold t k; omega, pow_add]
    change 7 * weight n p * (2 ^ t * x) ≤ _
    have hx' : x - 1 + 1 = x := by omega
    rcases hb with ⟨h, hb⟩ | ⟨h, hb⟩
    · rw [show 2 ^ t = x by rw [h]]
      nlinarith [congrArg (fun z => z * (7 * weight n p + 4) * (x + 1)) hx']
    · rw [show 2 ^ t = 2 * x by rw [h, pow_succ']]
      nlinarith [Nat.mul_le_mul_right x hb,
        congrArg (fun z => z * (7 * weight n p + 4) * (2 * x + 1)) hx']
  have hw' : (0 : ℚ) < weight n p := by exact_mod_cast (show 0 < weight n p by omega)
  field_simp
  linarith [show (7 : ℚ) * weight n p * (2 * 2 ^ e) ≤
      (7 * (weight n p : ℚ) + 4) * sigmaBiunitary (2 ^ e) by exact_mod_cast hnat]

-- Both corrections can be paid for by the smaller weight d, even if the
-- same prime occurs in both sums. For d ≥ 5 the product of the two
-- correction factors is strictly less than 1 + 1/d.
private theorem largeImpossible (he : 7 ≤ n.factorization 2) (hf : 5 ≤ n.factorization 3) :
    False := by
  have h5 := excludeFive hn hs he hf
  obtain ⟨a, ha, ha', h2⟩ := twoWeight hn hs he h5
  obtain ⟨b, hb, hb', h3⟩ := threeWeight hn hs hf h5
  let d : ℚ := min (a : ℚ) (b : ℚ)
  have hd : 5 ≤ d := le_min (by exact_mod_cast ha) (by exact_mod_cast hb)
  have hd0 : 0 < d := by linarith
  have hd' : R n 2 * R n 3 * (1 + 1 / d) ≤ 3 := by
    unfold d
    rcases min_choice (a : ℚ) (b : ℚ) with h | h
    · rw [h]; exact ha'
    · rw [h]; exact hb'
  have h2' : 2 ≤ R n 2 * (1 + 4 / (7 * d)) := h2.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_left
      (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))))
      (by unfold R; positivity))
  have h3' : 3 / 2 ≤ R n 3 * (1 + 3 / (8 * d)) := h3.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_left
      (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))))
      (by unfold R; positivity))
  have hlt : (1 + 4 / (7 * d)) * (1 + 3 / (8 * d)) < 1 + 1 / d := by
    field_simp
    linarith
  have hm := mul_le_mul h2' h3' (by norm_num) (by linarith)
  have hpos : 0 < R n 2 * R n 3 := by
    have h2p : 0 < R n 2 := pos_of_mul_pos_left (by linarith : 0 < R n 2 * (1 + 4 / (7 * d)))
      (by positivity)
    have h3p : 0 < R n 3 := pos_of_mul_pos_left (by linarith : 0 < R n 3 * (1 + 3 / (8 * d)))
      (by positivity)
    positivity
  linarith [mul_lt_mul_of_pos_left hlt hpos]

omit hn hs

-- Remove small factors before looking for a large prime. The coprimality check
-- certifies that the remaining cofactor contains no prime at most b.
private def largeFactor (x b : ℕ) : Bool :=
  let d := x / Nat.gcd x (b.factorial ^ 8)
  decide (1 < d) && (Nat.gcd d b.factorial == 1)

private theorem largeFactor_spec {x b : ℕ} (h : largeFactor x b = true) :
    ∃ p : ℕ, p.Prime ∧ b < p ∧ p ∣ x := by
  let d := x / Nat.gcd x (b.factorial ^ 8)
  have hd : 1 < d ∧ d.Coprime b.factorial := by
    simpa only [largeFactor, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, d, Nat.Coprime]
      using h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd.1.ne'
  refine ⟨p, hp, ?_, hpd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))⟩
  exact lt_of_not_ge fun hle =>
    (hp.coprime_iff_not_dvd.mp (hd.2.of_dvd_left hpd)) (Nat.dvd_factorial hp.pos hle)

set_option maxRecDepth 4096 in
private theorem smallIndices : ∀ i : Fin 256,
    let f := i.val
    let a := 3 ^ (f / 2 + 1) + 1
    let b := 3 ^ ((f + 1) / 2) - 1
    f < 9 ∨ 10 ∣ a * b ∨
      (largeFactor a 127 = true ∧ largeFactor b 127 = true) ∨
      (8 ∣ a * b ∧ largeFactor a 16 = true ∧ largeFactor b 10 = true) := by
  decide +kernel

private theorem largeIndices {k t : ℕ} (hk : 128 ≤ k) (ht : k ≤ t) :
    (∃ p : ℕ, p.Prime ∧ 127 < p ∧ p ∣ 3 ^ t + 1) ∧
    (∃ q : ℕ, q.Prime ∧ 127 < q ∧ q ∣ 3 ^ k - 1) := by
  obtain ⟨p, hp, hmod⟩ := exists_primitivePrimeDivisor_pow_add_one 3 t
    (by decide) (by omega) (by omega) (by omega)
  obtain ⟨q, hq, -⟩ := primitive_minus_outside k (by omega)
  have hm := primitivePrimeDivisor_pow_sub_one_mod_eq_one 3 k q (by omega) hq
  refine ⟨⟨p, hp.prime, ?_, by exact_mod_cast hp.dvd⟩, q, hq.prime, ?_, ?_⟩
  · by_contra! h
    rw [Nat.mod_eq_of_lt (by omega : p < 2 * t)] at hmod
    have := hp.prime.two_le
    omega
  · by_contra! h
    rw [Nat.mod_eq_of_lt (by omega : q < k)] at hm
    have := hq.prime.two_le
    omega
  · have hd : (q : ℤ) ∣ ((3 ^ k - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (3 : ℕ)))]
      push_cast
      exact hq.dvd
    exact_mod_cast hd

-- Either both primes are large, or the extra factor of two leaves room
-- for no other odd prime besides 3 and this pair.
private theorem factorsThree {f : ℕ} (hf : 9 ≤ f) (h5 : ¬ 5 ∣ sigmaBiunitary (3 ^ f)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ sigmaBiunitary (3 ^ f) ∧
      q ∣ sigmaBiunitary (3 ^ f) ∧
      (127 < p ∧ 127 < q ∨ 4 ∣ sigmaBiunitary (3 ^ f) ∧ 16 < p ∧ 10 < q) := by
  let t := f / 2 + 1
  let k := (f + 1) / 2
  let a := 3 ^ t + 1
  let b := 3 ^ k - 1
  have hform : 2 * sigmaBiunitary (3 ^ f) = a * b := by
    rw [three_formula f t (1 - f % 2) (by omega) (by unfold t; omega) (by omega),
      show t - (1 - f % 2) = k by unfold t k; omega]
  obtain ⟨p, q, hp, hq, hd, hd', hl⟩ : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ a ∧ q ∣ b ∧
      (127 < p ∧ 127 < q ∨ 4 ∣ sigmaBiunitary (3 ^ f) ∧ 16 < p ∧ 10 < q) := by
    by_cases h : f < 256
    · have hc := smallIndices ⟨f, h⟩
      change f < 9 ∨ 10 ∣ a * b ∨ _ at hc
      rcases hc with h' | h' | ⟨ha, hb⟩ | ⟨h4, ha, hb⟩
      · omega
      · exact (h5 (by omega)).elim
      · obtain ⟨p, hp, hl, hd⟩ := largeFactor_spec ha
        obtain ⟨q, hq, hl', hd'⟩ := largeFactor_spec hb
        exact ⟨p, q, hp, hq, hd, hd', .inl ⟨hl, hl'⟩⟩
      · obtain ⟨p, hp, hl, hd⟩ := largeFactor_spec ha
        obtain ⟨q, hq, hl', hd'⟩ := largeFactor_spec hb
        change 8 ∣ a * b at h4
        exact ⟨p, q, hp, hq, hd, hd', .inr ⟨by omega, hl, hl'⟩⟩
    · obtain ⟨⟨p, hp, hl, hd⟩, q, hq, hl', hd'⟩ :=
        largeIndices (k := k) (t := t) (by unfold k; omega) (by unfold k t; omega)
      exact ⟨p, q, hp, hq, hd, hd', .inl ⟨hl, hl'⟩⟩
  refine ⟨p, q, hp, hq, ?_, ?_, ?_, hl⟩
  · rintro rfl
    have hb : b + 1 = 3 ^ k := Nat.sub_add_cancel (one_le_pow₀ (by decide))
    rcases (show t = k ∨ t = k + 1 by unfold t k; omega) with h | h
    · have : a = b + 2 := by unfold a; rw [h]; omega
      have hh := Nat.dvd_sub hd hd'
      rw [show a - b = 2 by omega] at hh
      have := Nat.le_of_dvd (by decide : 0 < 2) hh
      omega
    · have : a = 3 * b + 4 := by unfold a; rw [h, pow_succ']; omega
      have hh := Nat.dvd_sub hd (dvd_mul_of_dvd_right hd' 3)
      rw [show a - 3 * b = 4 by omega] at hh
      have := Nat.le_of_dvd (by decide : 0 < 4) hh
      omega
  · have h := dvd_mul_of_dvd_left hd b
    rw [← hform] at h
    exact (hp.dvd_mul.mp h).resolve_left fun hh =>
      (by have := Nat.le_of_dvd (by decide : 0 < 2) hh; omega)
  · have h := dvd_mul_of_dvd_right hd' a
    rw [← hform] at h
    exact (hq.dvd_mul.mp h).resolve_left fun hh =>
      (by have := Nat.le_of_dvd (by decide : 0 < 2) hh; omega)

private theorem ratioUpper {p b : ℕ} (hp : p.Prime) (hd : p ∣ n) (hn : 0 < n)
    (hb : 1 < b) (hle : b ≤ p) : R n p ≤ (b : ℚ) / (b - 1 : ℚ) := by
  let g := n.factorization p
  have h : sigmaBiunitary (p ^ g) * (p - 1) ≤ p ^ (g + 1) := by
    rw [prime_power_sum p g hp (hp.factorization_pos_of_dvd hn.ne' hd)]
    apply le_trans (Nat.mul_le_mul_right _ (show
      (∑ i ∈ range (g + 1), if 2 * i = g then 0 else p ^ i) ≤ ∑ i ∈ range (g + 1), p ^ i by
        apply sum_le_sum
        intro i _
        split <;> simp))
    rw [geom_sum_mul_of_one_le hp.one_le]
    omega
  have hb' : (1 : ℚ) < b := by exact_mod_cast hb
  have hp' : (b : ℚ) ≤ p := by exact_mod_cast hle
  have hp1 : (1 : ℚ) < p := hb'.trans_le hp'
  apply le_trans (b := (p : ℚ) / (p - 1 : ℚ))
  · change (sigmaBiunitary (p ^ g) : ℚ) / (p : ℚ) ^ g ≤ _
    rw [div_le_div_iff₀ (by positivity) (by linarith), ← pow_succ']
    have hc := Nat.cast_le (α := ℚ) |>.mpr h
    push_cast [Nat.cast_sub hp.one_le] at hc
    exact hc
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

include hn hs

-- After removing 2, 3 and two specified odd primes, at most one prime remains.
private theorem remainderPrimes (he : n.factorization 2 = 4) (h3 : 3 ∣ n)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hq5 : 5 ≤ q)
    (hpq : p ≠ q) (hd : p ∣ n) (hd' : q ∣ n) :
    ∃ s : Finset ℕ, s.card ≤ 1 ∧
      (∀ r, r ∈ s ↔ r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ p ∧ r ≠ q) ∧
      (sigmaBiunitary n : ℚ) / n = R n 2 * (R n 3 * (R n p * (R n q * ∏ r ∈ s, R n r))) := by
  have h2 : 2 ∣ n := by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) hn.ne').mpr (by omega)
    simpa using this
  have hc : n.primeFactors.card ≤ 5 := by
    by_contra! hh
    apply not_thirtyTwo_dvd_sigmaBiunitary n hn.ne' hs he
    exact (pow_dvd_pow 2 (show 5 ≤ n.primeFactors.card - 1 by omega)).trans
      (two_pow_card_primeFactors_sub_one_dvd_sigmaBiunitary_of_even n hn
        (even_iff_two_dvd.mpr h2))
  let a := n.primeFactors.erase 2
  let b := a.erase 3
  let c := b.erase p
  let s := c.erase q
  have h2m := Nat.prime_two.mem_primeFactors h2 hn.ne'
  have h3m : 3 ∈ a := mem_erase.mpr ⟨by decide, Nat.prime_three.mem_primeFactors h3 hn.ne'⟩
  have hpm : p ∈ b := mem_erase.mpr ⟨by omega, mem_erase.mpr
    ⟨by omega, hp.mem_primeFactors hd hn.ne'⟩⟩
  have hqm : q ∈ c := mem_erase.mpr ⟨hpq.symm, mem_erase.mpr
    ⟨by omega, mem_erase.mpr ⟨by omega, hq.mem_primeFactors hd' hn.ne'⟩⟩⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · have ha : a.card = n.primeFactors.card - 1 := card_erase_of_mem h2m
    have hb : b.card = a.card - 1 := card_erase_of_mem h3m
    have hc' : c.card = b.card - 1 := card_erase_of_mem hpm
    have hs' : s.card = c.card - 1 := card_erase_of_mem hqm
    omega
  · intro r
    simp only [s, c, b, a, mem_erase]
    tauto
  · rw [sigmaBiunitary_ratio_prod n hn.ne']
    change ∏ r ∈ n.primeFactors, R n r = _
    rw [← mul_prod_erase _ _ h2m, ← mul_prod_erase a _ h3m, ← mul_prod_erase b _ hpm,
      ← mul_prod_erase c _ hqm]

private theorem fourLarge (he : n.factorization 2 = 4) (hf : 9 ≤ n.factorization 3)
    (h5 : ¬ 5 ∣ n) : False := by
  have h3 := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 1) hn.ne').mpr (by omega)
  rw [pow_one] at h3
  have force {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p)
      (hd : p ∣ sigmaBiunitary (3 ^ n.factorization 3)) :=
    prime_dvd_of_sigmaBiunitary_prime_pow n 3 p hn.ne' hs Nat.prime_three hp (by omega) hd
  obtain ⟨p, q, hp, hq, hpq, hd, hd', hl⟩ := factorsThree hf
    (fun h => h5 (force Nat.prime_five le_rfl h))
  have hp5 : 5 ≤ p := by omega
  have hq5 : 5 ≤ q := by omega
  have hpn := force hp hp5 hd
  have hqn := force hq hq5 hd'
  obtain ⟨s, hc, hm, hprod⟩ := remainderPrimes hn hs he h3 hp hq hp5 hq5 hpq hpn hqn
  have h2 : R n 2 = 27 / 16 := by
    unfold R
    rw [he, show (2 : ℕ) ^ 4 = 16 by decide, sigmaBiunitary_sixteen]
    norm_num
  have heq : (sigmaBiunitary n : ℚ) / n = 3 := by
    rw [hs, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by positivity)]
  rw [heq, h2] at hprod
  have h3u := ratioUpper Nat.prime_three h3 hn (by decide : 1 < 3) le_rfl
  have hnonneg (r : ℕ) : 0 ≤ R n r := by unfold R; positivity
  have hs0 : 0 ≤ ∏ r ∈ s, R n r := prod_nonneg fun r _ => hnonneg r
  rcases hl with ⟨hl, hl'⟩ | ⟨h4, hl, hl'⟩
  · have hsu : (∏ r ∈ s, R n r) ≤ 7 / 6 := by
      rcases (show s.card = 0 ∨ s.card = 1 by omega) with h | h
      · rw [card_eq_zero.mp h, prod_empty]; norm_num
      obtain ⟨r, hr⟩ := card_eq_one.mp h
      have hh := (hm r).mp (by simp [hr])
      obtain ⟨hrp, hrd, -⟩ := Nat.mem_primeFactors.mp hh.1
      have hr5 : r ≠ 5 := by rintro rfl; contradiction
      have hr6 : r ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hrp
      have hr4 : r ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hrp
      have := hrp.two_le
      rw [hr, prod_singleton]
      convert ratioUpper hrp hrd hn (by decide : 1 < 7) (by omega) using 1
      norm_num
    have hpu := ratioUpper hp hpn hn (by decide : 1 < 128) hl
    have hqu := ratioUpper hq hqn hn (by decide : 1 < 128) hl'
    have hbad := mul_le_mul_of_nonneg_left
      (mul_le_mul h3u (mul_le_mul hpu (mul_le_mul hqu hsu hs0 (by norm_num))
        (mul_nonneg (hnonneg _) hs0) (by norm_num))
        (mul_nonneg (hnonneg _) (mul_nonneg (hnonneg _) hs0)) (by norm_num))
      (by norm_num : (0 : ℚ) ≤ 27 / 16)
    rw [← hprod] at hbad
    norm_num at hbad
  · have hempty : s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨hrm, h2r, h3r, hpr, hqr⟩ := (hm r).mp hr
      obtain ⟨hrp, hrd, -⟩ := Nat.mem_primeFactors.mp hrm
      have evenSum {u : ℕ} (hu : u.Prime) (hu2 : u ≠ 2) (hud : u ∣ n) :=
        two_dvd_sigmaBiunitary_odd_prime_pow u _ hu hu2
          (hu.factorization_pos_of_dvd hn.ne' hud)
      apply not_thirtyTwo_dvd_sigmaBiunitary n hn.ne' hs he
      simpa using sigmaBiunitary_divisibility_list n hn.ne' [(3, 4), (p, 2), (q, 2), (r, 2)]
        (by simp; omega) (by simp [hp, hq, hrp, Nat.prime_three]) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro x (rfl | rfl | rfl | rfl)
          · exact h4
          · exact evenSum hp (by omega) hpn
          · exact evenSum hq (by omega) hqn
          · exact evenSum hrp h2r hrd)
    rw [hempty, prod_empty, mul_one] at hprod
    have hpu := ratioUpper hp hpn hn (by decide : 1 < 17) hl
    have hqu := ratioUpper hq hqn hn (by decide : 1 < 11) hl'
    have hbad := mul_le_mul_of_nonneg_left
      (mul_le_mul h3u (mul_le_mul hpu hqu (hnonneg _) (by norm_num))
        (mul_nonneg (hnonneg _) (hnonneg _)) (by norm_num))
      (by norm_num : (0 : ℚ) ≤ 27 / 16)
    rw [← hprod] at hbad
    norm_num at hbad

private theorem fourSmall (he : n.factorization 2 = 4) (hf : 5 ≤ n.factorization 3)
    (hf' : n.factorization 3 < 9) (h5 : ¬ 5 ∣ n) : False := by
  have h7p : Nat.Prime 7 := by decide
  have h13p : Nat.Prime 13 := by decide
  have h41p : Nat.Prime 41 := by decide
  have force {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
      (hd : q ∣ sigmaBiunitary (p ^ n.factorization p)) :=
    prime_dvd_of_sigmaBiunitary_prime_pow n p q hn.ne' hs hp hq hq3 hd
  have hform := sigmaBiunitary_prime_pow_eq_mul_sum Nat.prime_three
    (n.factorization 3) (by omega)
  have hf56 : n.factorization 3 = 5 ∨ n.factorization 3 = 6 := by
    by_contra h
    apply h5
    apply force Nat.prime_three Nat.prime_five (by decide)
    rcases (show n.factorization 3 = 7 ∨ n.factorization 3 = 8 by omega) with h | h <;>
      rw [hform, h] <;> norm_num [sum_range_succ]
  have h13 : 13 ∣ n := by
    apply force Nat.prime_three h13p (by decide)
    rcases hf56 with h | h <;> rw [hform, h] <;> norm_num [sum_range_succ]
  have h7 : 7 ∣ n := by
    rcases hf56 with h | h
    · apply force Nat.prime_three h7p (by decide)
      rw [hform, h]
      norm_num [sum_range_succ]
    have h41 : 41 ∣ n := by
      apply force Nat.prime_three h41p (by decide)
      rw [hform, h]
      norm_num [sum_range_succ]
    have hg := h13p.factorization_pos_of_dvd hn.ne' h13
    by_cases h1 : n.factorization 13 = 1
    · apply force h13p h7p (by decide)
      rw [h1, pow_one, sigmaBiunitary_thirteen]
      decide
    have h3 := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 1) hn.ne').mpr (by omega)
    rw [pow_one] at h3
    obtain ⟨s, hc, hm, -⟩ := remainderPrimes hn hs he h3 h13p h41p
      (by decide) (by decide) (by decide) h13 h41
    obtain ⟨p, q, hpq, hp, hq, hd, hd', ho, ho'⟩ :=
      exists_two_primes_dvd_sigmaBiunitary_thirteen_pow (n.factorization 13) (by omega)
    have mem {r : ℕ} (hr : r.Prime) (hdr : r ∣ sigmaBiunitary (13 ^ n.factorization 13))
        (hr' : r ∉ ({2, 3, 41, 547} : Finset ℕ)) : r ∈ s := by
      simp only [mem_insert, mem_singleton, not_or] at hr'
      have hne : r ≠ 13 := by
        rintro rfl
        exact not_prime_dvd_sigma_prime_power 13 _ h13p hg hdr
      exact (hm r).mpr ⟨hr.mem_primeFactors (force h13p hr hr'.2.1 hdr) hn.ne',
        hr'.1, hr'.2.1, hne, hr'.2.2.1⟩
    exact (hpq (card_le_one.mp hc p (mem hp hd ho) q (mem hq hd' ho'))).elim
  have h7ne : n.factorization 7 ≠ 2 := by
    intro h
    exact h5 (force h7p Nat.prime_five (by decide) (by
      rw [h, sigmaBiunitary_prime_pow_two _ h7p]; decide))
  have h13ne : n.factorization 13 ≠ 2 := by
    intro h
    exact h5 (force h13p Nat.prime_five (by decide) (by
      rw [h, sigmaBiunitary_prime_pow_two _ h13p]; decide))
  have h7b := (sigmaBiunitary_prime_pow_div_ge 7 _ h7p
    (h7p.factorization_pos_of_dvd hn.ne' h7)).2.1 h7ne
  have h13b := (sigmaBiunitary_prime_pow_div_ge 13 _ h13p
    (h13p.factorization_pos_of_dvd hn.ne' h13)).2.1 h13ne
  have h2 : R n 2 = 27 / 16 := by
    unfold R
    rw [he, show (2 : ℕ) ^ 4 = 16 by decide, sigmaBiunitary_sixteen]
    norm_num
  have bad := sigmaBiunitary_ratio_list_bound n hn.ne' hs
    [(2, 27 / 16), (3, 1066 / 729), (7, 8 / 7), (13, 14 / 13)]
    (by decide) (by decide) (by norm_num [List.mem_cons]) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl)
      · exact h2.ge
      · exact sigmaBiunitary_three_ratio _ (by change 3 ≤ n.factorization 3; omega)
          (by change n.factorization 3 ≠ 4; omega)
      · convert h7b using 1; norm_num
      · convert h13b using 1; norm_num)
  norm_num at bad

end Helpers

/-- **The only biunitary triperfect number divisible by $27$ is $2160$.** For every positive
integer $N$ divisible by $27$, $\sigma^{**}(N) = 3N$ if and only if $N = 2160$, where
$\sigma^{**}$ is the biunitary divisor sum.

Source: Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
Journal of Integer Sequences 28 (2025), Article 25.4.5, Theorem 1 (`jis-2025-25.4.5-thm-1`). -/
public theorem sigmaBiunitary_eq_three_mul_iff_of_twentySeven_dvd (N : ℕ) (hN : 0 < N)
    (h27 : 27 ∣ N) : sigmaBiunitary N = 3 * N ↔ N = 2160
    := by
  constructor
  · intro hs
    have hf := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 3) hN.ne').mp h27
    have he := four_le_factorization_two_of_biunitaryTriperfect N hN hs hf
    have h5 := factorization_two_ne_five_of_biunitaryTriperfect N hN hs hf
    have h6 := factorization_two_ne_six_of_biunitaryTriperfect N hN hs hf
    rcases (by omega : N.factorization 2 = 4 ∨ 7 ≤ N.factorization 2) with h | h
    · by_cases hle : N.factorization 3 ≤ 4
      · exact eq_2160_of_factorization_two_eq_four N hN hs hf h hle
      have hf5 : 5 ≤ N.factorization 3 := by omega
      have hn5 := not_five_dvd_of_factorization_two_eq_four N hN hs h hf5
      by_cases h9 : 9 ≤ N.factorization 3
      · exact (fourLarge hN hs h h9 hn5).elim
      exact (fourSmall hN hs h hf5 (by omega) hn5).elim
    · have ha := not_seven_le_and_factorization_three_eq_three N hN hs hf
      have hb := not_seven_le_and_factorization_three_eq_four N hN hs hf
      have hlarge : 5 ≤ N.factorization 3 := by omega
      exact (largeImpossible hN hs h hlarge).elim
  · rintro rfl
    rw [show (2160 : ℕ) = 16 * (27 * 5) by decide,
      sigmaBiunitary_mul_of_coprime (by decide : Nat.Coprime 16 (27 * 5)),
      sigmaBiunitary_mul_of_coprime (by decide : Nat.Coprime 27 5),
      sigmaBiunitary_sixteen, sigmaBiunitary_twentySeven,
      show sigmaBiunitary 5 = 6 by decide]

end

end MetaMathlibExt
