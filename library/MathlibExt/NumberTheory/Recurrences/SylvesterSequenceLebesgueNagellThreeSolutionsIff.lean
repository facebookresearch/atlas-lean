/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Defs
import MathlibExt.Algebra.QuadraticAlgebra.SmallDiscriminant
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coprime solutions of $x^2 + 3 = 4y^n$

For `n ≥ 3`, the coprime positive solutions of `x ^ 2 + 3 = 4 * y ^ n` are `x = y = 1` and
`(n, x, y) = (3, 37, 7)`.
-/

namespace MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted.LebesgueNagellThree

noncomputable section

open Nat Finset

private def prod3 (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (3 * (n - k) + 1) * prod3 n k

private lemma prod3_mod {n k x q : ℕ} (hk : k ≤ n) (hx : 3 * x ≡ 1 [MOD q]) :
    3 ^ k * ((n + x).choose k * k !) ≡ prod3 n k [MOD q] := by
  rw [mul_comm ((n + x).choose k), ← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp [prod3, Nat.ModEq]
  | succ k ih =>
    rw [Nat.descFactorial_succ, prod3, pow_succ,
      show 3 ^ k * 3 * ((n + x - k) * (n + x).descFactorial k) =
        (3 * (n - k) + 3 * x) * (3 ^ k * (n + x).descFactorial k) by
          rw [show n + x - k = n - k + x by omega]; ring]
    exact (hx.add_left _).mul (ih (by omega))

private lemma inv_mod_three {q : ℕ} (hq : ¬3 ∣ q) : ∃ x : ℕ, 3 * x ≡ 1 [MOD q] := by
  rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with h | h
  · refine ⟨(2 * q + 1) / 3, ?_⟩
    rw [show 3 * ((2 * q + 1) / 3) = q * 2 + 1 by omega]
    exact Nat.ModEq.modulus_mul_add
  · refine ⟨(q + 1) / 3, ?_⟩
    rw [show 3 * ((q + 1) / 3) = q * 1 + 1 by omega]
    exact Nat.ModEq.modulus_mul_add

private lemma inv_residue {q x : ℕ} (hq : 1 < q) (hx : 3 * x ≡ 1 [MOD q]) :
    q + 1 ≤ 3 * (x % q) ∧ 3 * (x % q) ≤ 2 * q + 1 := by
  have h : 3 * (x % q) % q = 1 := by
    rw [Nat.mul_mod_mod, show 3 * x % q = 1 % q from hx, Nat.mod_eq_of_lt hq]
  have hl := Nat.mod_lt x (show 0 < q by omega)
  have h1 := Nat.div_add_mod (3 * (x % q)) q
  have h2 : 3 * (x % q) / q < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  by_cases he : 3 * (x % q) / q = 0
  · rw [he, mul_zero] at h1; omega
  have h3 := Nat.mul_le_mul_left q (Nat.one_le_iff_ne_zero.mpr he)
  have h4 := Nat.mul_le_mul_left q (Nat.le_of_lt_succ h2)
  omega

private def carry (q a b : ℕ) := if q ≤ a % q + b % q then 1 else 0

private lemma carry_bound {m k x q : ℕ} (hq : 1 < q) (hx : 3 * x ≡ 1 [MOD q])
    (hk : k ≤ 4 * m) :
    carry q (3 * m) (3 * m) ≤ carry q m (3 * m) + carry q (4 * m) (4 * m - k) +
      carry q k (4 * m + x - k) := by
  have hq0 : 0 < q := by omega
  by_cases h : q ≤ 3 * m % q + 3 * m % q
  · by_cases h₁ : q ≤ m % q + 3 * m % q
    · simp [carry, h, h₁]; omega
    have h4 : 4 * m % q = m % q + 3 * m % q := by
      rw [show 4 * m = m + 3 * m by omega, Nat.add_mod, Nat.mod_eq_of_lt (by omega)]
    have h3 : 3 * m % q ≤ 3 * (m % q) := by
      rw [← Nat.mul_mod_mod]; exact Nat.mod_le _ _
    by_cases h₂ : q ≤ 4 * m % q + (4 * m - k) % q
    · simp [carry, h, h₁, h₂]
    have hk1 : 4 * m % q ≤ k % q + (4 * m - k) % q := by
      conv_lhs => rw [← Nat.add_sub_of_le hk, Nat.add_mod]
      exact Nat.mod_le _ _
    have hi := inv_residue hq hx
    have hx1 : (4 * m + x) % q ≤ 4 * m % q + x % q - q := by
      rw [Nat.add_mod, Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_le _ _
    have h₃ : q ≤ k % q + (4 * m + x - k) % q := by
      by_contra! he
      have he' : (4 * m + x) % q = k % q + (4 * m + x - k) % q := by
        conv_lhs => rw [← Nat.add_sub_of_le (show k ≤ 4 * m + x by omega), Nat.add_mod,
          Nat.mod_eq_of_lt he]
      omega
    simp [carry, h, h₁, h₂, h₃]
  · simp [carry, h]

private lemma choose_carry {n k p b : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (hb : Nat.log p n < b) :
    (n.choose k).factorization p = ∑ i ∈ Ico 1 b, carry (p ^ i) k (n - k) := by
  rw [Nat.factorization_choose hp hk hb]; simp [carry]

private lemma choose_factor_bound {m k x p b : ℕ} (hp : p.Prime) (hk : k ≤ 4 * m)
    (hb : Nat.log p (6 * m) < b) (hx : 3 * x ≡ 1 [MOD p ^ b]) :
    ((6 * m).choose (3 * m)).factorization p ≤ ((4 * m).choose m).factorization p +
      ((8 * m - k).choose (4 * m)).factorization p + ((4 * m + x).choose k).factorization p := by
  let c := b + Nat.log p (8 * m + x) + 1
  have hc (z : ℕ) (hz : z ≤ 8 * m + x) : Nat.log p z < c := by
    have := Nat.log_mono_right (b := p) hz
    unfold c; omega
  rw [choose_carry hp (by omega) hb, choose_carry hp (by omega) (hc (4 * m) (by omega)),
    choose_carry hp (by omega) (hc (8 * m - k) (by omega)),
    choose_carry hp (by omega) (hc (4 * m + x) (by omega)),
    show 6 * m - 3 * m = 3 * m by omega, show 4 * m - m = 3 * m by omega,
    show 8 * m - k - 4 * m = 4 * m - k by omega,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right
    (show b ≤ c by unfold c; omega)))
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hi, hi'⟩ := Finset.mem_Ico.mp hi
  exact carry_bound (one_lt_pow₀ hp.one_lt (by omega)) (hx.of_dvd (pow_dvd_pow _ hi'.le)) hk

private lemma factor_mul {u v p : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (u * v).factorization p = u.factorization p + v.factorization p := by
  rw [Nat.factorization_mul hu hv]; rfl

private lemma three_factor_bound (m : ℕ) :
    ((6 * m).choose (3 * m)).factorization 3 + (4 * m)!.factorization 3 ≤
      ((4 * m).choose m).factorization 3 + 2 * m := by
  have h1 := congrArg (fun z : ℕ => z.factorization 3)
    (Nat.choose_mul_factorial_mul_factorial (by omega : 3 * m ≤ 6 * m))
  have h2 := congrArg (fun z : ℕ => z.factorization 3)
    (Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 4 * m))
  change (_ * _ * _ : ℕ).factorization 3 = (6 * m)!.factorization 3 at h1
  change (_ * _ * _ : ℕ).factorization 3 = (4 * m)!.factorization 3 at h2
  have h6 := Nat.choose_ne_zero (show 3 * m ≤ 6 * m by omega)
  have h4 := Nat.choose_ne_zero (show m ≤ 4 * m by omega)
  rw [show 6 * m - 3 * m = 3 * m by omega, factor_mul (by positivity) (by positivity),
    factor_mul h6 (by positivity),
    show (6 * m)!.factorization 3 = (2 * m)!.factorization 3 + 2 * m from
      (show 6 * m = 3 * (2 * m) by omega).symm ▸
        Nat.factorization_factorial_mul (n := 2 * m) prime_three,
    factorization_factorial_mul prime_three] at h1
  rw [show 4 * m - m = 3 * m by omega, factor_mul (by positivity) (by positivity),
    factor_mul h4 (by positivity),
    factorization_factorial_mul prime_three] at h2
  have := Nat.factorization_factorial_le_div_pred prime_three (2 * m)
  omega

-- A common factor of the coefficients at degrees divisible by four.
private lemma common_factor {m k : ℕ} (hk : k ≤ 4 * m) :
    (6 * m).choose (3 * m) * k ! ∣ (4 * m).choose m * (8 * m - k).choose (4 * m) *
      prod3 (4 * m) k * 3 ^ (4 * m - k + k / 2) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p j hp hj
  have h6 := Nat.choose_ne_zero (show 3 * m ≤ 6 * m by omega)
  have h4 := Nat.choose_ne_zero (show m ≤ 4 * m by omega)
  have h8 := Nat.choose_ne_zero (show 4 * m ≤ 8 * m - k by omega)
  rw [hp.pow_dvd_iff_le_factorization (by positivity), factor_mul h6 (by positivity)] at hj
  by_cases h : p = 3
  · subst p
    rw [show (4 * m).choose m * (8 * m - k).choose (4 * m) * prod3 (4 * m) k *
        3 ^ (4 * m - k + k / 2) = (4 * m).choose m * 3 ^ (4 * m - k + k / 2) *
          ((8 * m - k).choose (4 * m) * prod3 (4 * m) k) by ring]
    apply dvd_mul_of_dvd_left
    rw [hp.pow_dvd_iff_le_factorization (by positivity), factor_mul h4 (by positivity),
      Nat.factorization_pow_self hp]
    have hf := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero k)
      (Nat.factorial_ne_zero (4 * m))).mpr (Nat.factorial_dvd_factorial hk) 3
    have := three_factor_bound m
    omega
  · let b := j + Nat.log p (6 * m) + 1
    have h3 : ¬3 ∣ p ^ b := fun hd => h ((Nat.prime_dvd_prime_iff_eq prime_three hp).mp
      (prime_three.dvd_of_dvd_pow hd)).symm
    obtain ⟨x, hx⟩ := inv_mod_three h3
    have hc := choose_factor_bound hp hk (show Nat.log p (6 * m) < b by unfold b; omega) hx
    apply dvd_mul_of_dvd_left
    refine ((prod3_mod hk hx).mul_left _).dvd_iff (pow_dvd_pow _ (show j ≤ b by unfold b; omega))
      |>.mp ?_
    have hnx := Nat.choose_ne_zero (show k ≤ 4 * m + x by omega)
    rw [hp.pow_dvd_iff_le_factorization (by positivity), factor_mul (by positivity) (by positivity),
      factor_mul h4 h8, factor_mul (by positivity) (by positivity), factor_mul hnx (by positivity)]
    omega

-- Homogeneous Jacobi coefficients for parameters 1/3 and -1/3.
private def cf (n k : ℕ) : ℝ :=
  ((2 * n - k).choose n : ℝ) * prod3 n k / (3 ^ k * k !)

private lemma prod3_shift (n k : ℕ) :
    prod3 (n + 1) (k + 1) = (3 * (n + 1) + 1) * prod3 n k := by
  induction k with
  | zero => simp [prod3]
  | succ k ih =>
    rw [prod3, ih, show prod3 n (k + 1) = (3 * (n - k) + 1) * prod3 n k from rfl,
      Nat.succ_sub_succ_eq_sub]; ring

private lemma cf_up {n k : ℕ} (hk : k ≤ n) :
    3 * (n + 1 : ℝ) * (k + 1) * cf (n + 1) (k + 1) =
      (2 * n - k + 1 : ℝ) * (3 * n + 4) * cf n k := by
  have h := Nat.add_one_mul_choose_eq (2 * n - k) n
  have h' : (2 * n - k + 1 : ℝ) * (2 * n - k).choose n =
      ((2 * n - k + 1).choose (n + 1) : ℝ) * (n + 1) := by
    have hj := congrArg (Nat.cast (R := ℝ)) h
    push_cast [Nat.cast_sub (show k ≤ 2 * n by omega)] at hj; exact hj
  unfold cf
  rw [show 2 * (n + 1) - (k + 1) = 2 * n - k + 1 by omega, prod3_shift, factorial_succ,
    pow_succ]
  push_cast
  have hf : (k ! : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination -(3 * n + 4 : ℝ) * prod3 n k * h'

private lemma cf_across {n k : ℕ} (hk : k ≤ n) :
    3 * (k + 1 : ℝ) * (2 * n - k) * cf n (k + 1) =
      (n - k : ℝ) * (3 * (n - k) + 1) * cf n k := by
  have h : (2 * n - k : ℝ) * (2 * n - (k + 1)).choose n =
      ((2 * n - k).choose n : ℝ) * (n - k) := by
    by_cases he : 2 * n - k = 0
    · have hn : n = 0 := by omega
      have hk' : k = 0 := by omega
      simp [hn, hk']
    have h1 := Nat.choose_mul_succ_eq (2 * n - (k + 1)) n
    rw [show 2 * n - (k + 1) + 1 = 2 * n - k by omega,
      show 2 * n - k - n = n - k by omega] at h1
    have h2 := congrArg (Nat.cast (R := ℝ)) h1
    push_cast [Nat.cast_sub hk, Nat.cast_sub (show k ≤ 2 * n by omega)] at h2
    rw [mul_comm]; exact h2
  unfold cf
  rw [prod3, factorial_succ, pow_succ]
  push_cast [Nat.cast_sub hk]
  have hf : (k ! : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination (3 * (n - k) + 1 : ℝ) * prod3 n k * h

private def c (n : ℕ) : ℝ := (3 * n - 1 : ℝ) * (3 * n + 1) / (3 * n)

private def prev (n k : ℕ) : ℝ := if k = 0 then 0 else cf (n - 1) (k - 1)

private lemma cf_down {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (2 * n - k : ℝ) * (3 * n + 1) * prev n k = 3 * n * k * cf n k := by
  cases k with
  | zero => simp [prev]
  | succ k =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h := cf_up (Nat.le_of_succ_le_succ hk)
    simp only [prev, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    push_cast
    linear_combination -h

private lemma cf_step {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (n + 1 : ℝ) * cf (n + 1) (k + 1) =
      (2 * n + 1) * (2 * cf n (k + 1) + cf n k) - c n / 3 * prev n k := by
  have hnk : 0 < (2 * n - k : ℝ) := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  unfold c
  have hn' : (0 : ℝ) < n := by positivity
  field_simp
  apply mul_left_cancel₀ (show (3 * (k + 1 : ℝ) * (2 * n - k)) ≠ 0 by positivity)
  linear_combination (9 * n * (2 * n - k) : ℝ) * cf_up hk -
    (18 * n * (2 * n + 1) : ℝ) * cf_across hk +
    (3 * (k + 1) * (3 * n - 1) : ℝ) * cf_down hn hk

private lemma cf_head (n : ℕ) :
    (n + 1 : ℝ) * cf (n + 1) 0 = 2 * (2 * n + 1) * cf n 0 := by
  have hc := Nat.choose_symm (show n ≤ 2 * n + 1 by omega)
  rw [show 2 * n + 1 - n = n + 1 by omega] at hc
  have hd := Nat.choose_succ_succ' (2 * n + 1) n
  rw [hc] at hd
  have hh := Nat.add_one_mul_choose_eq (2 * n) n
  rw [hc] at hh
  simp [cf, prod3, show 2 * (n + 1) = 2 * n + 1 + 1 by omega, hd]
  have h0 := congrArg (Nat.cast (R := ℝ)) hh
  push_cast at h0
  linear_combination -2 * h0

private abbrev V := QuadraticAlgebra ℝ (-3) 0
private abbrev cx := algebraMap ℝ V
private def d : V := ⟨0, 1⟩
private def z : V := ⟨37 / 2, -1 / 2⟩

private lemma d_sq : d ^ 2 = -3 := by ext <;> norm_num [d, pow_two]
open QuadraticAlgebra

private lemma z_eq : 2 * z + d = 37 := by
  ext <;> norm_num [z, d, re_ofNat, im_ofNat]

private def term (n k : ℕ) := cx (cf n k) * d ^ k * z ^ (n - k)
private def prevTerm (n k : ℕ) := if k = 0 then (0 : V) else term (n - 1) (k - 1)
private def P (n : ℕ) := ∑ k ∈ range (n + 1), term n k

private lemma term_end {n : ℕ} (hn : 0 < n) : term n (n + 1) = 0 := by
  simp [term, cf, Nat.choose_eq_zero_of_lt (show 2 * n - (n + 1) < n by omega)]

private lemma term_shift {n k : ℕ} (hk : k ≤ n) :
    cx (prev n k) * d ^ (k + 1) * z ^ (n - k) = -3 * prevTerm n k := by
  cases k with
  | zero => simp [prev, prevTerm]
  | succ k =>
    simp only [prev, prevTerm, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, term]
    rw [show n - (k + 1) = n - 1 - k by omega, pow_add d k 2, d_sq]
    ring

private lemma term_step {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ((n : V) + 1) * term (n + 1) (k + 1) =
      (2 * n + 1) * (2 * z * term n (k + 1) + d * term n k) + cx (c n) * prevTerm n k := by
  have h := congrArg cx (cf_step hn hk)
  simp only [map_sub, map_mul, map_add, map_natCast, map_one, map_ofNat] at h
  have hc : cx (c n / 3) * 3 = cx (c n) := by
    rw [← map_ofNat cx 3, ← map_mul, div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  have hz : z * term n (k + 1) = cx (cf n (k + 1)) * d ^ (k + 1) * z ^ (n - k) := by
    rcases hk.eq_or_lt with rfl | hlt
    · rw [term_end hn]
      simp [cf, Nat.choose_eq_zero_of_lt (show 2 * k - (k + 1) < k by omega)]
    rw [term, show n - k = n - (k + 1) + 1 by omega, pow_succ z]; ring
  have hd : d * term n k = cx (cf n k) * d ^ (k + 1) * z ^ (n - k) := by
    rw [term, pow_succ]; ring
  rw [mul_assoc (2 : V) z, hz, hd, term, Nat.succ_sub_succ_eq_sub, ← mul_assoc, ← mul_assoc, h]
  linear_combination -cx (c n / 3) * term_shift hk + prevTerm n k * hc

private lemma term_zero (n : ℕ) :
    (n + 1 : V) * term (n + 1) 0 = (2 * n + 1) * (2 * z * term n 0) := by
  have h := congrArg cx (cf_head n)
  simp only [map_mul, map_add, map_natCast, map_one, map_ofNat] at h
  simp only [term, Nat.sub_zero, pow_zero, mul_one, pow_succ]
  linear_combination z ^ (n + 1) * h

private lemma P_rec {n : ℕ} (hn : 0 < n) :
    (n + 1 : V) * P (n + 1) = (2 * n + 1) * 37 * P n + cx (c n) * P (n - 1) := by
  have ht : term n 0 + ∑ k ∈ range (n + 1), term n (k + 1) = P n := by
    rw [add_comm, ← sum_range_succ', sum_range_succ, term_end hn, add_zero]; rfl
  have hp : ∑ k ∈ range (n + 1), prevTerm n k = P (n - 1) := by
    rw [sum_range_succ', P, Nat.sub_add_cancel hn]
    simp [prevTerm]
  have hs : (n + 1 : V) * (∑ k ∈ range (n + 1), term (n + 1) (k + 1)) =
      (2 * n + 1) * (2 * z * (∑ k ∈ range (n + 1), term n (k + 1)) + d * P n) +
      cx (c n) * (∑ k ∈ range (n + 1), prevTerm n k) := by
    simp only [P, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => term_step hn (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [show P (n + 1) = _ from sum_range_succ' (term (n + 1)) (n + 1), mul_add, hs,
    term_zero, hp, ← z_eq]
  linear_combination (2 * n + 1 : V) * (2 * z) * ht

private def scale (m : ℕ) : ℝ :=
  3 ^ (4 * m) * (4 * m).choose m / (6 * m).choose (3 * m)

private lemma scale_pos (m : ℕ) : 0 < scale m := by
  have := Nat.choose_pos (show m ≤ 4 * m by omega)
  have := Nat.choose_pos (show 3 * m ≤ 6 * m by omega)
  unfold scale; positivity

private lemma scale_eq (m : ℕ) : scale m =
    3 ^ (4 * m) * (4 * m)! * (3 * m)! / ((m ! : ℝ) * (6 * m)!) := by
  have h4 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 4 * m by omega)
  have h6 := Nat.choose_mul_factorial_mul_factorial (show 3 * m ≤ 6 * m by omega)
  rw [show 4 * m - m = 3 * m by omega] at h4
  rw [show 6 * m - 3 * m = 3 * m by omega] at h6
  have := Nat.choose_pos (show 3 * m ≤ 6 * m by omega)
  unfold scale
  rw [← h4, ← h6]
  push_cast
  field_simp

private lemma scale_step (m : ℕ) : scale (m + 1) = scale m *
    (27 * (4 * m + 1 : ℝ) * (4 * m + 3) / ((6 * m + 1) * (6 * m + 5))) := by
  rw [scale_eq, scale_eq, show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by omega,
    show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by omega,
    show 6 * (m + 1) = 6 * m + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
  field_simp
  ring

private lemma scale_bound (m : ℕ) : scale m ≤ 2 * (25 / 2) ^ m := by
  induction m with
  | zero => norm_num [scale]
  | succ m ih =>
    rw [scale_step, pow_succ, ← mul_assoc]
    by_cases hm : m = 0
    · norm_num [hm, scale]
    apply mul_le_mul ih _ (by positivity) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    nlinarith

private lemma coeff_integer {m k : ℕ} (hk : k ≤ 4 * m) :
    ∃ w : ℤ, scale m * cf (4 * m) k * (-3) ^ (k / 2) = w := by
  obtain ⟨w, hw⟩ := common_factor hk
  refine ⟨w * (-1) ^ (k / 2), ?_⟩
  have hh := congrArg (Nat.cast (R := ℝ)) hw
  push_cast at hh ⊢
  have := Nat.choose_pos (show 3 * m ≤ 6 * m by omega)
  unfold scale cf
  rw [show 2 * (4 * m) = 8 * m by omega, show (-3 : ℝ) = 3 * (-1) by norm_num, mul_pow]
  have hpow : (3 : ℝ) ^ (4 * m) = 3 ^ (4 * m - k) * 3 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hpow]
  rw [pow_add] at hh
  field_simp
  linear_combination hh

private def lattice (x : V) : Prop := ∃ a b : ℤ, 2 * x.re = 2 * (a : ℝ) + b ∧ 2 * x.im = b

private lemma lattice_add {x y : V} (hx : lattice x) (hy : lattice y) : lattice (x + y) := by
  obtain ⟨a, b, ha, hb⟩ := hx
  obtain ⟨u, v, hu, hv⟩ := hy
  refine ⟨a + u, b + v, ?_, ?_⟩ <;> simp only [re_add, im_add, Int.cast_add] <;> linarith

private lemma lattice_z {x : V} (hx : lattice x) (n : ℕ) : lattice (x * z ^ n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    obtain ⟨a, b, ha, hb⟩ := ih
    rw [pow_succ, ← mul_assoc]
    refine ⟨19 * a + b, -a + 18 * b, ?_, ?_⟩ <;> simp [z] at * <;> linarith

private lemma lattice_term {m k : ℕ} (hk : k ≤ 4 * m) :
    lattice (cx (scale m) * term (4 * m) k) := by
  obtain ⟨w, hw⟩ := coeff_integer hk
  have hd : d ^ k = cx ((-3) ^ (k / 2)) * d ^ (k % 2) := by
    rw [map_pow, map_neg, map_ofNat, ← d_sq, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [term, ← mul_assoc, ← mul_assoc, hd, ← mul_assoc, ← map_mul, ← map_mul, hw]
  apply lattice_z
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h
  · exact ⟨w, 0, by simp [h, cx], by simp [h, cx]⟩
  · refine ⟨-w, 2 * w, ?_, ?_⟩ <;> simp [h, cx, d]

private lemma lattice_P (m : ℕ) : lattice (cx (scale m) * P (4 * m)) := by
  rw [P, Finset.mul_sum]
  apply Finset.sum_induction _ _ (fun _ _ => lattice_add) (by exact ⟨0, 0, by simp⟩)
  exact fun k hk => lattice_term (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

private lemma c_pos {n : ℕ} (hn : 0 < n) : 0 < c n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold c
  have : (0 : ℝ) < 3 * n - 1 := by linarith
  positivity

private lemma c_formula {n : ℕ} (hn : 0 < n) : (n : ℝ) * c n = 3 * (n : ℝ) ^ 2 - 1 / 3 := by
  unfold c; field_simp; ring

private lemma c_le {n : ℕ} (hn : 0 < n) : c n ≤ 3 * n := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
  rw [c_formula hn]; nlinarith

-- The two real components of the Jacobi recurrence have initial values (1,t) and (0,1/3).
private def U (a b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => a
  | 1, t => a * t + b
  | n + 2, t => ((2 * (n + 1 : ℝ) + 1) * t * U a b (n + 1) t + c (n + 1) * U a b n t) /
      (n + 2 : ℝ)

private abbrev A := U 1 0
private abbrev B := U 0 (1 / 3)
private def r (n : ℕ) (t : ℝ) := B n t / A n t

private lemma U_eq (a b : ℝ) (n : ℕ) (t : ℝ) :
    (n + 2 : ℝ) * U a b (n + 2) t =
      (2 * (n + 1 : ℝ) + 1) * t * U a b (n + 1) t + c (n + 1) * U a b n t := by
  rw [U, mul_div_cancel₀ _ (by positivity)]

private lemma U_scale (a b w : ℝ) (n : ℕ) (t : ℝ) :
    U (w * a) (w * b) n t = w * U a b n t := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]; ring
  | more n h₀ h₁ => rw [U, U, h₀, h₁]; ring

private lemma deriv_step {m t c₀ c₁ x₀ x₁ y₀ y₁ : ℝ} (hm : 0 < m)
    (hc : (m + 1) * c₁ = 3 * (2 * m + 1) + m * c₀) :
    ((2 * m + 1) * (x₁ + t * ((m * t * x₁ + y₁ + c₀ * x₀) / (t ^ 2 + 3))) +
      c₀ * ((m * x₁ - m * t * x₀ + y₀) / (t ^ 2 + 3))) / (m + 1) =
      ((m + 1) * t * (((2 * m + 1) * t * x₁ + c₀ * x₀) / (m + 1)) +
        (((2 * m + 1) * t * y₁ + c₀ * y₀) / (m + 1)) + c₁ * x₁) / (t ^ 2 + 3) := by
  field_simp
  linear_combination -x₁ * hc

private lemma deriv_pair (a b : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (U a b (n + 1)) (((n + 1 : ℝ) * t * U a b (n + 1) t +
      U (-b) (a / 3) (n + 1) t + c (n + 1) * U a b n t) / (t ^ 2 + 3)) t ∧
    HasDerivAt (U a b n) (((n + 1 : ℝ) * U a b (n + 1) t -
      (n + 1 : ℝ) * t * U a b n t + U (-b) (a / 3) n t) / (t ^ 2 + 3)) t := by
  induction n with
  | zero =>
    constructor
    · convert (((hasDerivAt_id' t).const_mul a).add_const b) using 1
      · simp [U]
      · norm_num [U, c]; field_simp; ring
    · convert hasDerivAt_const t a using 1
      · simp [U]
      · norm_num [U]; left; ring
  | succ n ih =>
    have hc : (n + 1 + 1 : ℝ) * c (n + 1 + 1) = 3 * (2 * (n + 1 : ℝ) + 1) +
        (n + 1 : ℝ) * c (n + 1) := by
      have h := c_formula (show 0 < n + 1 + 1 by omega)
      have h' := c_formula (show 0 < n + 1 by omega)
      push_cast at h h'; linear_combination h - h'
    constructor
    · have h := (((((hasDerivAt_id' t).mul ih.1).const_mul (2 * (n + 1 : ℝ) + 1))).add
        (ih.2.const_mul (c (n + 1)))).div_const (n + 2 : ℝ)
      convert h using 1
      · funext s; rw [U]; simp only [Pi.add_apply, Pi.mul_apply]; ring
      · rw [U, U]
        push_cast
        convert (deriv_step (m := (n : ℝ) + 1) (t := t) (by positivity) hc
          (x₀ := U a b n t) (x₁ := U a b (n + 1) t) (y₀ := U (-b) (a / 3) n t)
          (y₁ := U (-b) (a / 3) (n + 1) t)).symm using 1 <;> ring
    · convert ih.1 using 1
      push_cast
      congr 1
      linear_combination U_eq a b n t

private lemma A_pos {t : ℝ} (ht : 37 ≤ t) (n : ℕ) : 0 < A n t := by
  have ht' : 0 < t := by linarith
  induction n using Nat.twoStepInduction with
  | zero => simp [A, U]
  | one => simpa [A, U]
  | more n h0 h1 =>
    have hc := c_pos (show 0 < n + 1 by omega)
    change 0 < U 1 0 (n + 2) t
    rw [U]; positivity

private lemma A_mono {t : ℝ} (ht : 37 ≤ t) (n : ℕ) : A n 37 ≤ A n t := by
  induction n using Nat.twoStepInduction with
  | zero => simp [A, U]
  | one => simpa [A, U]
  | more n h0 h1 =>
    have hc := c_pos (show 0 < n + 1 by omega)
    have ha := A_pos (by norm_num : (37 : ℝ) ≤ 37) (n + 1)
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n + 2 by positivity)
    rw [U_eq, U_eq]
    exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) h1 ha.le
      (by have : 0 < t := by linarith
          positivity)) (mul_le_mul_of_nonneg_left h0 hc.le)

private lemma A_upper (n : ℕ) : A n 37 ≤ 75 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [A, U]
  | one => norm_num [A, U]
  | more n h0 h1 =>
    have hc := c_pos (show 0 < n + 1 by omega)
    have hc' := c_le (show 0 < n + 1 by omega)
    push_cast at hc'
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n + 2 by positivity)
    rw [U_eq]
    refine (_root_.add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
      ((mul_le_mul_of_nonneg_left h0 hc.le).trans
        (mul_le_mul_of_nonneg_right hc' (by positivity)))).trans ?_
    simp only [pow_succ]
    nlinarith [show (0 : ℝ) ≤ 75 ^ n by positivity, show (0 : ℝ) ≤ n * 75 ^ n by positivity]

private lemma A_lower_aux (n : ℕ) : (74 : ℝ) ^ n ≤ (n + 1) * A n 37 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [A, U]
  | one => norm_num [A, U]
  | more n _ h1 =>
    have hc := c_pos (show 0 < n + 1 by omega)
    have h0 := A_pos (le_refl (37 : ℝ)) n
    have h := A_pos (le_refl (37 : ℝ)) (n + 1)
    push_cast at h1 ⊢
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n + 2 by positivity)
    rw [mul_left_comm, U_eq, pow_succ]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (n + 2) * 74 by positivity)
    have h3 := mul_nonneg (show (0 : ℝ) ≤ n + 3 by positivity) (mul_nonneg hc.le h0.le)
    change (0 : ℝ) < U 1 0 (n + 1) 37 at h
    unfold A at h2 h3
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ n + 1 by positivity) h.le]

private lemma A_lower (n : ℕ) : 72 ^ n ≤ 40 * A n 37 := by
  have h : (n + 1 : ℝ) * 72 ^ n ≤ 40 * 74 ^ n := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 36 by norm_num) n
    have ht : (n + 1 : ℝ) ≤ 40 * (1 + 1 / 36 : ℝ) ^ n := by linarith
    rw [show (74 : ℝ) = (1 + 1 / 36) * 72 by norm_num, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n + 1 by positivity)
  rw [mul_left_comm _ (40 : ℝ)]
  exact h.trans (mul_le_mul_of_nonneg_left (A_lower_aux n) (by norm_num))

private lemma B_bound {t : ℝ} (ht : 37 ≤ t) (n : ℕ) : 0 ≤ B n t ∧ 3 * t * B n t ≤ A n t := by
  have ht' : 0 < t := by linarith
  induction n using Nat.twoStepInduction with
  | zero => simp [A, B, U]
  | one => simp [A, B, U]; linarith
  | more n h0 h1 =>
    have hc := c_pos (show 0 < n + 1 by omega)
    obtain ⟨h00, h01⟩ := h0
    obtain ⟨h10, h11⟩ := h1
    constructor
    · change 0 ≤ U 0 (1 / 3) (n + 2) t
      rw [U]; positivity
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n + 2 by positivity)
    rw [mul_left_comm, U_eq, U_eq]
    rw [mul_add, mul_left_comm _ ((2 * (n + 1 : ℝ) + 1) * t), mul_left_comm _ (c (n + 1))]
    exact add_le_add (mul_le_mul_of_nonneg_left h11 (by positivity))
      (mul_le_mul_of_nonneg_left h01 hc.le)

private lemma r_bound {t : ℝ} (ht : 37 ≤ t) (n : ℕ) :
    0 ≤ r n t ∧ r n t ≤ 1 / 100 ∧ 3 * t * r n t ≤ 1 := by
  have ha := A_pos ht n
  obtain ⟨h0, h1⟩ := B_bound ht n
  unfold r
  refine ⟨div_nonneg h0 ha.le, (div_le_iff₀ ha).mpr (by nlinarith), ?_⟩
  rwa [← mul_div_assoc, div_le_iff₀ ha, one_mul]

private def det (n : ℕ) (t : ℝ) := A (n + 1) t * B n t - B (n + 1) t * A n t

private lemma det_step (n : ℕ) (t : ℝ) :
    (n + 2 : ℝ) * det (n + 1) t = -(c (n + 1) * det n t) := by
  unfold det A B
  linear_combination U 0 (1 / 3) (n + 1) t * U_eq 1 0 n t - U 1 0 (n + 1) t * U_eq 0 (1 / 3) n t

private lemma det_bound (n : ℕ) (t : ℝ) :
    det n t ≠ 0 ∧ |c (n + 1) * det n t| ≤ 3 ^ (n + 1) := by
  induction n with
  | zero => norm_num [det, A, B, U, c]
  | succ n ih =>
    have h := det_step n t
    have h1 := c_pos (show 0 < n + 1 by omega)
    have h2 := c_pos (show 0 < n + 2 by omega)
    constructor
    · intro he; rw [he, mul_zero] at h
      exact mul_ne_zero h1.ne' ih.1 (by linarith)
    rw [abs_mul, abs_of_pos h2, pow_succ _ (n + 1)]
    have hc := c_le (show 0 < n + 2 by omega)
    push_cast at hc
    refine (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans ?_
    rw [mul_assoc, ← abs_of_pos (show (0 : ℝ) < n + 2 by positivity), ← abs_mul, h, abs_neg]
    linarith [ih.2]

private lemma r_deriv {t : ℝ} (ht : 37 ≤ t) (n : ℕ) :
    HasDerivAt (r (n + 1)) ((-(1 + 3 * r (n + 1) t ^ 2) / 3 +
      c (n + 1) * det n t / A (n + 1) t ^ 2) / (t ^ 2 + 3)) t := by
  have hA := (deriv_pair 1 0 n t).1
  have hB := (deriv_pair 0 (1 / 3) n t).1
  have ha := A_pos ht (n + 1)
  have hc := U_scale 1 0 (-(1 / 3)) (n + 1) t
  rw [mul_one, mul_zero] at hc
  rw [neg_zero] at hA
  rw [zero_div, hc] at hB
  convert hB.div hA ha.ne' using 1
  · rfl
  unfold r det A B
  unfold A at ha
  field_simp; ring

private def F (t x : ℝ) := 1 - 9 * x ^ 2 - 3 * t * x + 3 * t * x ^ 3
-- The residual of the cubic at the ratio of the two components.
private def f (n : ℕ) (t : ℝ) := F t (r n t)
private def K (t x : ℝ) := -18 * x - 3 * t + 9 * t * x ^ 2

private lemma F_deriv (g : ℝ → ℝ) (t w : ℝ)
    (h : HasDerivAt g ((-(1 + 3 * g t ^ 2) / 3 + w) / (t ^ 2 + 3)) t) :
    HasDerivAt (fun s => F s (g s))
      (((t - 3 * g t) * F t (g t) + K t (g t) * w) / (t ^ 2 + 3)) t := by
  have h1 := (hasDerivAt_id' t).const_mul 3
  have h2 := (((h.pow 2).const_mul 9).const_sub 1).sub (h1.mul h) |>.add (h1.mul (h.pow 3))
  convert h2 using 1
  · rfl
  unfold F K
  simp only [Pi.pow_apply]
  field_simp; ring

private def eps (n : ℕ) : ℝ := 3 ^ n / A n 37 ^ 2

private lemma eps_pos (n : ℕ) : 0 < eps n := by
  have := A_pos (le_refl (37 : ℝ)) n
  unfold eps; positivity

private lemma error_bound_aux {t x w e : ℝ} (ht : 37 ≤ t) (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hw : |w| ≤ e) (a : ℝ) :
    0 ≤ 2 * a * (((t - 3 * x) * a + K t x * w) / (t ^ 2 + 3)) * t -
      (a ^ 2 - 100 * e ^ 2) := by
  have ht0 : 0 < t := by linarith
  have hk : |K t x| ≤ 4 * t := by
    have hxs : x ^ 2 ≤ 1 / 100 := by nlinarith
    unfold K
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg ht0.le (sq_nonneg x),
      mul_le_mul_of_nonneg_left hxs ht0.le]
  have hk' : (K t x * w) ^ 2 ≤ 16 * t ^ 2 * e ^ 2 := by
    have h := mul_le_mul hk hw (abs_nonneg w) (by positivity)
    rw [← abs_mul] at h
    nlinarith only [sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2]
  have h0 : 0 ≤ (t ^ 2 / 2 - 6 * t * x - 3) * a ^ 2 := by
    apply mul_nonneg _ (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hx' ht0.le]
  field_simp
  nlinarith only [h0, hk', sq_nonneg (t * a + 2 * (K t x * w)), sq_nonneg e, sq_nonneg (e * t)]

private def errFun (n : ℕ) (t : ℝ) := (f n t ^ 2 - 100 * eps n ^ 2) / t

private lemma errFun_deriv {t : ℝ} (ht : 37 ≤ t) (n : ℕ) :
    ∃ v : ℝ, HasDerivAt (errFun (n + 1)) v t ∧ 0 ≤ v := by
  let w := c (n + 1) * det n t / A (n + 1) t ^ 2
  have hε : |w| ≤ eps (n + 1) := by
    have ha := A_pos (le_refl (37 : ℝ)) (n + 1)
    have ham := A_mono ht (n + 1)
    unfold w eps
    rw [abs_div, abs_of_nonneg (sq_nonneg (A (n + 1) t))]
    exact div_le_div₀ (by positivity) (det_bound n t).2 (by positivity)
      (pow_le_pow_left₀ ha.le ham 2)
  have h := F_deriv _ t w (r_deriv ht n)
  have ht0 : 0 < t := by linarith
  refine ⟨_, (((h.pow 2).sub_const (100 * eps (n + 1) ^ 2)).div (hasDerivAt_id' t) ht0.ne'), ?_⟩
  apply div_nonneg _ (sq_nonneg _)
  obtain ⟨hx, hx', -⟩ := r_bound ht (n + 1)
  convert error_bound_aux ht hx hx' hε (F t (r (n + 1) t)) using 1
  norm_num

private lemma errFun_mono (n : ℕ) : MonotoneOn (errFun (n + 1)) (Set.Ici 37) := by
  have hd (t : ℝ) (ht : 37 ≤ t) := (errFun_deriv ht n).choose_spec
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun t ht => (hd t ht).1.continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).1.differentiableAt.differentiableWithinAt
  intro t ht
  rw [(hd t (interior_subset ht)).1.deriv]
  exact (hd t (interior_subset ht)).2

private lemma f_bound {n : ℕ} (hn : 0 < n) : |f n 37| ≤ 10 * eps n := by
  have h0 : errFun n 37 ≤ 0 := by
    by_contra! h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let t := 37 + 4 / errFun (m + 1) 37
    have ht : 37 ≤ t := le_add_of_nonneg_right (by positivity)
    have ht0 : 0 < t := by linarith
    have h1 := errFun_mono m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    have h2 : 4 < errFun (m + 1) 37 * t := by
      unfold t; rw [mul_add, mul_div_cancel₀ _ h.ne']; linarith
    have h3 : |f (m + 1) t| ≤ 2 := by
      obtain ⟨hx, hx', htx⟩ := r_bound ht (m + 1)
      unfold f F
      have hsq : r (m + 1) t ^ 2 ≤ 1 / 100 := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith only [hx, hsq, htx, sq_nonneg (r (m + 1) t),
        mul_le_mul_of_nonneg_right htx (sq_nonneg (r (m + 1) t)),
        show 0 ≤ t * r (m + 1) t ^ 3 by positivity, show 0 ≤ t * r (m + 1) t by positivity]
    have h4 := (le_div_iff₀ ht0).mp h1
    nlinarith only [h2, h4, sq_nonneg (eps (m + 1)), sq_le_sq' (abs_le.mp h3).1 (abs_le.mp h3).2]
  unfold errFun at h0
  have := eps_pos n
  rw [abs_le]; constructor <;> nlinarith

private lemma P_parts (n : ℕ) : (P n).re = A n 37 ∧ (P n).im = B n 37 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [P, sum_range_succ, term, cf, prod3, A, B, U, cx, re_one, im_one]
  | one => norm_num [P, sum_range_succ, term, cf, prod3, A, B, U, cx, re_one, im_one,
      z, d, Nat.choose]
  | more n h0 h1 =>
    have h := P_rec (show 0 < n + 1 by omega)
    rw [Nat.add_sub_cancel] at h
    have hR := congrArg QuadraticAlgebra.re h
    have hI := congrArg QuadraticAlgebra.im h
    simp only [re_mul, im_mul, re_natCast, im_natCast, re_add, im_add, re_one, im_one, re_ofNat,
      im_ofNat, cx, algebraMap_re, algebraMap_im, h0.1, h0.2, h1.1, h1.2, mul_zero, zero_mul,
      add_zero, Nat.cast_add, Nat.cast_one] at hR hI
    constructor <;> apply mul_left_cancel₀ (show (n + 2 : ℝ) ≠ 0 by positivity) <;> rw [U_eq]
    · convert hR using 1; ring
    · convert hI using 1; ring

private def gap (x : ℝ) (n : ℕ) := B n 37 - x * A n 37

private lemma gap_step (x : ℝ) (n : ℕ) :
    (n + 2 : ℝ) * gap x (n + 2) =
      (2 * (n + 1 : ℝ) + 1) * 37 * gap x (n + 1) + c (n + 1) * gap x n := by
  unfold gap A B
  linear_combination U_eq 0 (1 / 3) n 37 - x * U_eq 1 0 n 37

private lemma gap_pos {x y : ℝ} {n : ℕ} (h0 : 0 ≤ gap x n * y) (h1 : 0 < gap x (n + 1) * y) :
    0 < gap x (n + 2) * y := by
  apply pos_of_mul_pos_right _ (show (0 : ℝ) ≤ n + 2 by positivity)
  rw [← mul_assoc, gap_step, add_mul, mul_assoc _ (gap x (n + 1)), mul_assoc _ (gap x n)]
  have hc := c_pos (show 0 < n + 1 by omega)
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) h1) (mul_nonneg hc.le h0)

private lemma r_ne (n : ℕ) : r n 37 ≠ r (n + 4) 37 := by
  let x := r n 37
  have h0 : gap x n = 0 := by
    unfold gap x r; rw [div_mul_cancel₀ _ (A_pos (le_refl _) n).ne', sub_self]
  have h1 : gap x (n + 1) ≠ 0 := by
    intro he
    apply (det_bound n 37).1
    unfold gap at h0 he
    unfold det
    linear_combination A (n + 1) 37 * h0 - A n 37 * he
  have hs := mul_self_pos.mpr h1
  have h2 := gap_pos (by rw [h0, zero_mul]) hs
  have h3 := gap_pos hs.le h2
  have h4 := gap_pos h2.le h3
  intro h
  have h4' : gap x (n + 4) = 0 := by
    unfold gap x; rw [h, r, div_mul_cancel₀ _ (A_pos (le_refl _) _).ne', sub_self]
  rw [h4', zero_mul] at h4
  exact lt_irrefl _ h4

private lemma scaled_error {m : ℕ} (hm : 0 < m) :
    2 * scale m * A (4 * m) 37 * |f (4 * m) 37| * 26000 ^ m ≤ 1600 := by
  have ha := A_pos (le_refl (37 : ℝ)) (4 * m)
  have hs := scale_pos m
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (f_bound (show 0 < 4 * m by omega)) (by positivity)) (by positivity))
  unfold eps
  field_simp
  have h : scale m * 3 ^ (4 * m) * 26000 ^ m ≤ 2 * 72 ^ (4 * m) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (scale_bound m)
      (by positivity)) (by positivity)).trans ?_
    rw [pow_mul, pow_mul, mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by norm_num)
  linarith [A_lower (4 * m)]

-- Rational approximations with simultaneous bounds on denominator and cubic residual.
private lemma approximant {m : ℕ} (hm : 0 < m) :
    ∃ p q : ℤ, 0 < q ∧ (p : ℝ) / q = r (4 * m) 37 ∧ (q : ℝ) ≤ 4 * 400000000 ^ m ∧
      (q : ℝ) * |f (4 * m) 37| * 26000 ^ m ≤ 1600 := by
  obtain ⟨a, b, ha, hb⟩ := lattice_P m
  simp only [re_mul, im_mul, cx, algebraMap_re, algebraMap_im, (P_parts _).1,
    (P_parts _).2, mul_zero, zero_mul, add_zero] at ha hb
  have hA := A_pos (le_refl (37 : ℝ)) (4 * m)
  have hs := scale_pos m
  have hq : ((2 * a + b : ℤ) : ℝ) = 2 * scale m * A (4 * m) 37 := by push_cast; linarith
  refine ⟨b, 2 * a + b, ?_, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < ((2 * a + b : ℤ) : ℝ) := by rw [hq]; positivity
    exact_mod_cast this
  · rw [hq, ← hb, r]; field_simp
  · rw [hq]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (scale_bound m) (by norm_num : (0 : ℝ) ≤ 2))
      (A_upper (4 * m)) hA.le (by positivity)).trans ?_
    rw [pow_mul, mul_assoc 2, mul_assoc 2, ← mul_pow]
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (25 / 2) * 75 ^ 4)
      (by norm_num : (25 / 2 : ℝ) * 75 ^ 4 ≤ 400000000) m
    linarith
  · rw [hq]; exact scaled_error hm

private def H (x y : ℤ) := x ^ 3 - 9 * x * y ^ 2 - 111 * x ^ 2 * y + 111 * y ^ 3

private lemma H_value {x : ℤ} (hx : x ≠ 0) (y : ℤ) :
    |F 37 ((y : ℝ) / x)| * |(x : ℝ)| ^ 3 = |(H x y : ℝ)| := by
  rw [← abs_pow, ← abs_mul]
  congr 1
  unfold F H
  push_cast
  have : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  field_simp; ring

private lemma F_sep {s t : ℝ} (hs : |s| ≤ 1 / 2) (ht : |t| ≤ 1 / 100) :
    75 * |s - t| ≤ |F 37 s| + |F 37 t| := by
  have h : 75 ≤ 111 + 9 * (s + t) - 111 * (s ^ 2 + s * t + t ^ 2) := by
    obtain ⟨h1,h2⟩ := abs_le.mp hs
    obtain ⟨h3,h4⟩ := abs_le.mp ht
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3),
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h4),
      mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h3)]
  have h' : F 37 t - F 37 s = (111 + 9 * (s + t) - 111 * (s ^ 2 + s * t + t ^ 2)) * (s - t) := by
    unfold F; ring
  rw [add_comm]
  refine le_trans ?_ (abs_sub (F 37 t) (F 37 s))
  rw [h', abs_mul]
  exact mul_le_mul_of_nonneg_right (h.trans (le_abs_self _)) (abs_nonneg _)

private lemma force_equal {X Y p q : ℤ} (hx : 0 < |(X : ℝ)|)
    (hxy : H X Y = 2744) (hs : |(Y : ℝ) / X| ≤ 1 / 2)
    (hq : 0 < q) (hp : |(p : ℝ) / q| ≤ 1 / 100) {a : ℝ}
    (h₁ : 2744 * (q : ℝ) < a * |(X : ℝ)| ^ 2)
    (h₂ : |(X : ℝ)| * (q * |F 37 ((p : ℝ) / q)|) < 75 - a) : q * Y = p * X := by
  have hx' := abs_pos.mp hx
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he := H_value (show X ≠ 0 by exact_mod_cast hx') Y
  rw [hxy] at he
  norm_num at he
  have h₃ : |(X : ℝ)| * (q * |F 37 ((Y : ℝ) / X)|) < a := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg |(X : ℝ)|)
    have h : |(X : ℝ)| * (q * |F 37 ((Y : ℝ) / X)|) * |(X : ℝ)| ^ 2 = 2744 * (q : ℝ) := by
      linear_combination (q : ℝ) * he
    rwa [h]
  have h₄ : |(q : ℝ) * Y - p * X| = |(Y : ℝ) / X - (p : ℝ) / q| * |(X : ℝ)| * q := by
    conv_rhs => rhs; rw [← abs_of_pos hq']
    rw [← abs_mul, ← abs_mul]
    congr 1; field_simp
  have h₅ : |((q * Y - p * X : ℤ) : ℝ)| < 1 := by
    push_cast
    rw [h₄]
    have h₆ := mul_le_mul_of_nonneg_right (F_sep hs hp) (mul_pos hx hq').le
    linarith only [h₂, h₃, h₆]
  have h₇ : |q * Y - p * X| < (1 : ℤ) := by exact_mod_cast h₅
  obtain ⟨h₈, h₉⟩ := abs_lt.mp h₇
  omega

private lemma growth {m : ℕ} (hm : 125 ≤ m) :
    (2744 : ℝ) * (4 * 400000000 ^ (m + 3)) < 70 * (26000 ^ m) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    rw [show m + 1 + 3 = m + 3 + 1 by omega, pow_succ, pow_succ 26000 m, mul_pow]
    linarith only [ih, show (0 : ℝ) < (26000 ^ m) ^ 2 by positivity]

private lemma large_eq {X Y : ℤ} (hxy : H X Y = 2744) (hs : |(Y : ℝ) / X| ≤ 1 / 2)
    {m j : ℕ} (hm : 125 ≤ m) (hlo : (26000 : ℝ) ^ m ≤ |(X : ℝ)|)
    (hhi : |(X : ℝ)| < (26000 : ℝ) ^ (m + 1)) (hj : m + 2 ≤ j) (hj' : j ≤ m + 3) :
    r (4 * j) 37 = (Y : ℝ) / X := by
  have hx : 0 < |(X : ℝ)| := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨p, q, hq, hr, h₁, h₂⟩ := approximant (show 0 < j by omega)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he : q * Y = p * X := by
    apply force_equal hx hxy hs hq (a := 70)
    · rw [hr, abs_of_nonneg (r_bound (le_refl _) _).1]
      exact (r_bound (le_refl _) _).2.1
    · have h₃ := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 400000000) hj'
      have h₄ := pow_le_pow_left₀ (by positivity) hlo 2
      linarith only [h₁, h₃, h₄, growth hm]
    · rw [hr]
      change |(X : ℝ)| * (q * |f (4 * j) 37|) < 75 - 70
      have h₅ : |(X : ℝ)| * 26000 ≤ (26000 : ℝ) ^ j := by
        refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) hj)
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right hhi.le (by norm_num)
      have h₆ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ (q : ℝ) * |f (4 * j) 37| by positivity)
      linarith only [h₆, h₂]
  rw [← hr, div_eq_div_iff hq'.ne' (abs_pos.mp hx)]
  exact_mod_cast he.symm.trans (mul_comm _ _)

private lemma not_large {X Y : ℤ} (hxy : H X Y = 2744) (hs : |(Y : ℝ) / X| ≤ 1 / 2) :
    |X| < 26000 ^ 125 := by
  by_contra! h
  have hx : (26000 : ℝ) ^ 125 ≤ |(X : ℝ)| := by exact_mod_cast h
  have h1 : 1 ≤ |(X : ℝ)| := le_trans (one_le_pow₀ (by norm_num)) hx
  obtain ⟨m, hlo, hhi⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 26000)
  have hm : 125 ≤ m := by
    by_contra! he
    exact hhi.not_ge ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 26000) he).trans hx)
  have ht (j : ℕ) := large_eq (j := j) hxy hs hm hlo hhi
  apply r_ne (4 * (m + 2))
  rw [show 4 * (m + 2) + 4 = 4 * (m + 3) by omega, ht (m + 2) le_rfl (by omega),
    ht (m + 3) (by omega) le_rfl]

private lemma H_eq_of_cross {X Y p q : ℤ} (he : q * Y = p * X) (hxy : H X Y = 2744) :
    H q p ∣ 2744 * p ^ 3 := by
  refine ⟨Y ^ 3, ?_⟩
  rw [← hxy]
  unfold H
  linear_combination (-((X * p) ^ 2 + (X * p) * (q * Y) + (q * Y) ^ 2) +
    9 * p ^ 2 * Y ^ 2 + 111 * p * Y * (X * p + q * Y)) * he

private abbrev valid (lo hi a p q : ℤ) :=
  0 ≤ lo ∧ 0 < a ∧ 0 < q ∧ 0 ≤ p ∧ 100 * p ≤ q ∧
  2744 * q < a * lo ^ 2 ∧ hi * |H q p| < (75 - a) * q ^ 2 ∧ ¬H q p ∣ 2744 * p ^ 3

private lemma cert {X Y : ℤ} (hxy : H X Y = 2744) (hs : |(Y : ℝ) / X| ≤ 1 / 2)
    (lo hi a p q : ℤ) (hv : valid lo hi a p q) (hl : lo ≤ |X|) : hi ≤ |X| := by
  obtain ⟨hlo, ha, hq, hp, hpq, h₁, h₂, h₃⟩ := hv
  by_contra! hu
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hxx : X ≠ 0 := by
    intro h; subst X; simp at hl
    rw [show lo = 0 by omega] at h₁; simp at h₁; omega
  apply h₃
  refine H_eq_of_cross (force_equal (a := a) (abs_pos.mpr (by exact_mod_cast hxx)) hxy hs hq
      ?_ ?_ ?_) hxy
  · rw [abs_of_nonneg (div_nonneg (by exact_mod_cast hp) hq'.le), div_le_iff₀ hq']
    have : 100 * (p : ℝ) ≤ q := by exact_mod_cast hpq
    linarith
  · have := h₁.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo hl 2) ha.le)
    exact_mod_cast this
  · have h₂' := (mul_le_mul_of_nonneg_right hu.le (abs_nonneg _)).trans_lt h₂
    have h₂'' : |(X : ℝ)| * |(H q p : ℝ)| < (75 - (a : ℝ)) * q ^ 2 := by exact_mod_cast h₂'
    rw [← H_value hq.ne' p, abs_of_pos hq'] at h₂''
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (q : ℝ))
    linarith only [h₂'']

private lemma small_zero {X Y : ℤ} (hxy : H X Y = 2744) (hs : |(Y : ℝ) / X| ≤ 1 / 2)
    (h10 : 10 ≤ |X|) (h70 : |X| ≤ 70) : Y = 0 := by
  have hl : 10 ≤ |(X : ℝ)| := by exact_mod_cast h10
  have hu : |(X : ℝ)| ≤ 70 := by exact_mod_cast h70
  have hx : 0 < |(X : ℝ)| := by linarith
  have gen (a : ℝ) := force_equal (a := a) hx hxy hs (by decide : (0 : ℤ) < 1)
    (by norm_num : |((0 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)| ≤ 1 / 100)
  rcases le_or_gt |(X : ℝ)| 45 with h | h
  · have he := gen (a := 29) (by rw [Int.cast_one, mul_one]; nlinarith) (by norm_num [F]; linarith)
    simpa using he
  · have he := gen (a := 3) (by rw [Int.cast_one, mul_one]; nlinarith) (by norm_num [F]; linarith)
    simpa using he

-- Certificates for consecutive intervals of |X|. The last two arguments are the numerator
-- and denominator of a continued fraction convergent of the small positive root of F(37, ·).
private lemma medium {X Y : ℤ} (hxy : H X Y = 2744) (hs : |(Y : ℝ) / X| ≤ 1 / 2)
    (hl : 70 ≤ |X|) : 26000 ^ 125 ≤ |X| := by
  have h1 := cert hxy hs 70 166 63 1 111 (by decide +kernel) hl
  have h2 := cert hxy hs 166 874 12 1 111 (by decide +kernel) h1
  have h3 := cert hxy hs 874 8174 6 14 1555 (by decide +kernel) h2
  have h4 := cert hxy hs 8174 1911102 8 1541 171162 (by decide +kernel) h3
  have h5 := cert hxy hs 1911102 10000000000000 14 157398676 17482590647 (by decide +kernel) h4
  have h6 := cert hxy hs 10000000000000 1500000000000000000000000 9
    2868600425585200916123
    318621275888725093455321
    (by decide +kernel) h5
  have h7 := cert hxy hs 1500000000000000000000000 (22 * 10 ^ 45) 32
    (230787715560130426857712377076500684075777127)
    (25634060336657676629275122951955641600918676244)
    (by decide +kernel) h6
  have h8 := cert hxy hs (22 * 10 ^ 45) (84 * 10 ^ 89) 11
    ((1599117497711047810002724 * 10 ^ 64 +
      8994199129945544367367315600971156241768185727895533417886037975))
    ((177617228552400328651636118 * 10 ^ 64 +
      2430089451666963440014032296287236536715949975419126081687329327))
    (by decide +kernel) h7
  have h9 := cert hxy hs (84 * 10 ^ 89) (11 * 10 ^ 179) 18
    (((41098658711743349725216815648949924973724184320493 * 10 ^ 64 +
      162206607326317157303301634917981354564493548331633150274466278) * 10 ^ 64 +
      3756371212613982799027224665669850069739405697617836847400913092))
    (((4564911501531114245019155967007403834473638678476865 * 10 ^ 64 +
      5189563783928969471237725867024769787101553220550445577141543249) * 10 ^ 64 +
      580494406653600238281972201489898492931109149087337214882327379))
    (by decide +kernel) h8
  have h10 := cert hxy hs (11 * 10 ^ 179) (23 * 10 ^ 357) 37
    ((((((1450318460476116544869150953254350686 * 10 ^ 64 +
      1982341569751275292605713030007334739680471776144487630507190749) * 10 ^ 64 +
      4314101152511138577233530387794353693800001337840569816532472501) * 10 ^ 64 +
      8079374555470005081966099189533283593197068846735077819838129646) * 10 ^ 64 +
      5882536371590657724799208419882505919672073407762462095528173027) * 10 ^ 64 +
      972754170706184792478934951785241442527554306440792378788553908))
    ((((((161089817250376326381674667076862076770 * 10 ^ 64 +
      2994757654098545447640428248341255122888127755355146985366486676) * 10 ^ 64 +
      7818509213557806346740764260045331727622677294422862781311628897) * 10 ^ 64 +
      8246406222583441659296083340980859767077289372254045731179704311) * 10 ^ 64 +
      5392266482601112605283047753298686701020966911817124391620164056) * 10 ^ 64 +
      661688435158135104175991620043777139090878278879086374218413151))
    (by decide +kernel) h9
  exact cert hxy hs (23 * 10 ^ 357) (26000 ^ 125) 1
    (((((((((10945518279572107071876594129747583527 * 10 ^ 64 +
      9868345302871483047646222916572187524471352009785712322953870273) * 10 ^ 64 +
      194711521574650273349491325366963672424004604326109249428499166) * 10 ^ 64 +
      1243247403631892523780531189007746430026603665069206072154201191) * 10 ^ 64 +
      2557801897384900538482193133725265332952192619814973105391115061) * 10 ^ 64 +
      4983626004701356038293613613629692763579567620095646378155104941) * 10 ^ 64 +
      4818896470893445336138818852807753320553759107847702979812339305) * 10 ^ 64 +
      5278870980281174174117593493675616255306682346334002254573971789) * 10 ^ 64 +
      4440158077833950810496018198678312963458908021351822052107035249))
    (((((((((1215740947535129522035708537374795203978 * 10 ^ 64 +
      9992069527164860152982673744706425226432702990013251119609659394) * 10 ^ 64 +
      3875601711267823209537755247535070707459658629745415949017791634) * 10 ^ 64 +
      7324093288483782546384670509272717160870038279319889711665800086) * 10 ^ 64 +
      7940422481532233451591055293314689530184529073022995712837178560) * 10 ^ 64 +
      4549525271177955937511469476493089162740828688714852424429422061) * 10 ^ 64 +
      1006625005399272676596784135448193887673508222924772181211489258) * 10 ^ 64 +
      972177728996537862514798172641713002858064975508351676268650314) * 10 ^ 64 +
      2144052845838434622502971523207197129459659154729757638667577746))
    (by decide +kernel) h10

private lemma thue_sector {u v : ℤ} (h : u ^ 3 - 3 * u * v ^ 2 + v ^ 3 = 1)
    (hu : |u| ≤ |v|) (hv : |u - v| ≤ |v|) :
    (u = 0 ∧ v = 1) ∨ (u = -1 ∧ v = -1) ∨ (u = 1 ∧ v = 3) := by
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
  have hv0 : v ≠ 0 := by
    intro he; subst v; rw [abs_zero] at hu₁ hu₂
    norm_num [show u = 0 by omega] at h
  have sec : 4 * |v| ≤ |5 * v - u| ∧ 2 * |3 * u - v| ≤ |5 * v - u| := by
    rcases lt_or_gt_of_ne hv0 with h' | h'
    · rw [abs_of_neg h'] at *
      rw [abs_of_neg (show 5 * v - u < 0 by omega)]
      rcases le_total 0 (3 * u - v) with hh | hh
      · rw [abs_of_nonneg hh]; omega
      · rw [abs_of_nonpos hh]; omega
    · rw [abs_of_pos h'] at *
      rw [abs_of_pos (show 0 < 5 * v - u by omega)]
      rcases le_total 0 (3 * u - v) with hh | hh
      · rw [abs_of_nonneg hh]; omega
      · rw [abs_of_nonpos hh]; omega
  obtain ⟨h₁,h₂⟩ := sec
  by_cases h10 : 10 ≤ |5 * v - u|
  · have hxy : H (5 * v - u) (3 * u - v) = 2744 := by
      unfold H; linear_combination 2744 * h
    have hs : |((3 * u - v : ℤ) : ℝ) / ((5 * v - u : ℤ) : ℝ)| ≤ 1 / 2 := by
      have hh : 2 * |((3 * u - v : ℤ) : ℝ)| ≤ |((5 * v - u : ℤ) : ℝ)| := by exact_mod_cast h₂
      have hx : 10 ≤ |((5 * v - u : ℤ) : ℝ)| := by exact_mod_cast h10
      rw [abs_div, div_le_iff₀ (by linarith)]; linarith
    have h70 : |5 * v - u| ≤ 70 := by
      by_contra! he
      exact (not_large hxy hs).not_ge (medium hxy hs he.le)
    have hy := small_zero hxy hs h10 h70
    have hu3 : u ^ 3 = 1 := by rw [show v = 3 * u by omega] at h; linear_combination h
    have hu' : u ∣ 1 := ⟨u ^ 2, by linear_combination -hu3⟩
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hu') with he | he
    · omega
    · norm_num [he] at hu3
  · have hle : |v| ≤ 2 := by omega
    obtain ⟨hvl, hvu⟩ := abs_le.mp hle
    have hul : -2 ≤ u := by omega
    have huu : u ≤ 2 := by omega
    interval_cases u <;> interval_cases v <;> norm_num at h <;> norm_num at hu <;> norm_num

private theorem thue {u v : ℤ} (h : u ^ 3 - 3 * u * v ^ 2 + v ^ 3 = 1) :
    (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = -1 ∧ v = -1) ∨ (u = 1 ∧ v = 3) ∨
      (u = -3 ∧ v = -2) ∨ (u = 2 ∧ v = -1) := by
  rcases le_total (max |u| |u - v|) |v| with h₀ | h₀
  · have := thue_sector h (le_trans (le_max_left _ _) h₀) (le_trans (le_max_right _ _) h₀)
    omega
  rcases le_total |u| |u - v| with hu | hu
  · rw [max_eq_right hu] at h₀
    have h' : (-v) ^ 3 - 3 * (-v) * (u - v) ^ 2 + (u - v) ^ 3 = 1 := by
      linear_combination h
    have := thue_sector h' (by rw [abs_neg]; exact h₀)
      (by rw [show -v - (u - v) = -u by ring, abs_neg]; exact hu)
    omega
  · rw [max_eq_left hu] at h₀
    have h' : (v - u) ^ 3 - 3 * (v - u) * (-u) ^ 2 + (-u) ^ 3 = 1 := by
      linear_combination h
    have := thue_sector h' (by rw [abs_neg, abs_sub_comm]; exact hu)
      (by rw [abs_neg, show v - u - -u = v by ring]; exact h₀)
    omega

end

section Eisenstein

open QuadraticAlgebra

/-- The Eisenstein integers `ℤ[ω]` with `ω² = -1 - ω`. -/
private abbrev E := QuadraticAlgebra ℤ (-1) (-1)

/-- A primitive cube root of unity. -/
private def om : E := ⟨0, 1⟩

private lemma om_cube : om ^ 3 = 1 := by decide

private lemma om_pow_mod (n : ℕ) : om ^ n = om ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, om_cube, one_pow, one_mul]

private lemma mk_one_eq (c : ℤ) : (⟨c, 1⟩ : E) = (c : E) + om := by
  ext <;> simp [om]

private lemma im_intCast_mul (r : ℤ) (z : E) : ((r : E) * z).im = r * z.im := by
  simp [QuadraticAlgebra.im_mul]

/-- The second coordinate, as an additive map. -/
private def imHom : E →+ ℤ where
  toFun z := z.im
  map_zero' := QuadraticAlgebra.im_zero
  map_add' := QuadraticAlgebra.im_add

private lemma im_dvd_im_pow (g : E) (k : ℕ) : g.im ∣ (g ^ k).im := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, im_mul]
    exact dvd_add (dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)) (dvd_mul_left _ _)

private lemma norm_mk (x y : ℤ) : (⟨x, y⟩ : E).norm = x ^ 2 - x * y + y ^ 2 := by
  simp [norm_def]; ring

private lemma norm_nonneg' (z : E) : 0 ≤ z.norm := by
  obtain ⟨x, y⟩ := z
  rw [norm_mk]; nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]

/-- A unit of `ℤ[ω]` has norm one. -/
private lemma norm_unit (u : Eˣ) : (u : E).norm = 1 := by
  have h := Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp u.isUnit)
  have := norm_nonneg' (u : E)
  omega

/-- The six units of `ℤ[ω]`, by coordinates. -/
private lemma unit_cases (u : Eˣ) : ∃ x y : ℤ, (u : E) = ⟨x, y⟩ ∧
    ((x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) ∨
      (x = 1 ∧ y = 1) ∨ (x = -1 ∧ y = -1)) := by
  have hn := norm_unit u
  rcases hu : (u : E) with ⟨x, y⟩
  rw [hu, norm_mk] at hn
  refine ⟨x, y, rfl, ?_⟩
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (2 * y - x), sq_nonneg x]
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (2 * x - y), sq_nonneg y]
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  interval_cases x <;> interval_cases y <;> simp_all

/-- Units of `ℤ[ω]` satisfy `u⁶ = 1`. -/
private lemma unit_pow_six (u : Eˣ) : (u : E) ^ 6 = 1 := by
  obtain ⟨x, y, hu, h⟩ := unit_cases u
  rw [hu]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

/-- If `a² - a + 1` is an `n`-th power with `n ≥ 2`, then `a + ω` is a unit times an `n`-th
power. -/
private lemma exists_unit_mul_pow {a Y : ℤ} {n : ℕ} (hn : 2 ≤ n) (h : a ^ 2 - a + 1 = Y ^ n) :
    ∃ (u : Eˣ) (g : E), (u : E) * g ^ n = ⟨a, 1⟩ := by
  let : EuclideanDomain E :=
    QuadraticAlgebra.SmallDiscriminant.euclideanDomain (by decide) (by decide)
  let : GCDMonoid E := EuclideanDomain.gcdMonoid E
  have h3 : (a ^ 2 - a + 1) % 3 = 1 := by
    have tab3 : ∀ t : ZMod 3, t ^ 2 - t + 1 = 0 ∨ t ^ 2 - t + 1 = 1 := by decide
    have tab9 : ∀ t : ZMod 9, t ^ 2 - t + 1 ≠ 0 := by decide
    rcases tab3 (a : ZMod 3) with h0 | h1
    · exfalso
      have hd3 : (3 : ℤ) ∣ a ^ 2 - a + 1 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; exact h0)
      rw [h] at hd3
      have hY : (3 : ℤ) ∣ Y := Int.prime_three.dvd_of_dvd_pow hd3
      have hd9 : (9 : ℤ) ∣ Y ^ n := by
        rw [show n = 2 + (n - 2) by omega, pow_add]
        exact dvd_mul_of_dvd_left (by simpa [pow_two] using mul_dvd_mul hY hY) _
      rw [← h] at hd9
      exact tab9 (a : ZMod 9) (by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr hd9
        push_cast at this; exact this)
    · have := (ZMod.intCast_eq_intCast_iff' (a ^ 2 - a + 1) 1 3).mp (by push_cast; exact h1)
      simpa using this
  let z : E := ⟨a, 1⟩
  have hz : z.norm = a ^ 2 - a + 1 := by simp only [z, norm_mk]; ring
  have hdel : (z - star z).norm = 3 := by
    simp only [z, star_mk]
    rw [show (⟨a, 1⟩ - ⟨a + -1 * 1, -1⟩ : E) = ⟨1, 2⟩ by ext <;> simp, norm_mk]
    norm_num
  have hc : IsCoprime z.norm (z - star z).norm := by
    rw [hz, hdel]
    generalize hN : a ^ 2 - a + 1 = N at h3
    exact ⟨1, -(N / 3), by omega⟩
  have hg : IsUnit (gcd z (star z)) := by
    apply isUnit_iff_norm_isUnit.mpr
    apply hc.isRelPrime
    · exact map_dvd QuadraticAlgebra.norm (gcd_dvd_left _ _)
    · exact map_dvd QuadraticAlgebra.norm (dvd_sub (gcd_dvd_left _ _) (gcd_dvd_right _ _))
  have hprod : z * star z = (Y : E) ^ n := by
    rw [← algebraMap_norm_eq_mul_star, hz, h]; push_cast; rfl
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow hg hprod
  exact ⟨u, d, by rw [mul_comm]; exact hu⟩

/-- Fermat's little theorem in `ℤ[ω]`, on the second coordinate. -/
private lemma im_pow_sub_dvd (c : ℤ) {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ∣ ((⟨c, 1⟩ : E) ^ p).im - (om ^ p).im := by
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (c : E) om
  rw [mk_one_eq, hu]
  refine ⟨((c : E) * om * u).im, ?_⟩
  rw [show (p : E) * (c : E) * om * u = ((p : ℤ) : E) * ((c : E) * om * u) by push_cast; ring]
  simp only [QuadraticAlgebra.im_add, im_intCast_mul, ← Int.cast_pow, QuadraticAlgebra.im_intCast]
  ring

/-- The binomial expansion of `(c + ω)ᵖ = ωᵖ (1 + c ω²)ᵖ`, on the second coordinate. -/
private lemma im_pow_eq_sum (c : ℤ) (p : ℕ) :
    ((⟨c, 1⟩ : E) ^ p).im =
      ∑ k ∈ Finset.range (p + 1), (p.choose k : ℤ) * c ^ k * (om ^ (p + 2 * k)).im := by
  have hz : (⟨c, 1⟩ : E) = om * ((c : E) * om ^ 2 + 1) := by
    rw [mk_one_eq, mul_add, mul_one, ← mul_assoc, mul_comm om (c : E), mul_assoc,
      ← pow_succ', om_cube, mul_one]
  rw [hz, mul_pow, add_pow, Finset.mul_sum]
  change imHom _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, mul_pow, ← pow_mul,
    show om ^ p * ((c : E) ^ k * om ^ (2 * k) * (p.choose k : E)) =
      (((p.choose k : ℤ) * c ^ k : ℤ) : E) * om ^ (p + 2 * k) by push_cast; rw [pow_add]; ring]
  exact im_intCast_mul _ _

private lemma im_om_pow_of_mod {n : ℕ} :
    (n % 3 = 0 → (om ^ n).im = 0) ∧ (n % 3 = 1 → (om ^ n).im = 1) ∧
      (n % 3 = 2 → (om ^ n).im = -1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [om_pow_mod, h] <;> decide

/-- `k (k - 1) C(p, k) = p (p - 1) C(p - 2, k - 2)`. -/
private lemma choose_two_step (n m : ℕ) :
    (m + 2) * (m + 1) * (n + 2).choose (m + 2) = (n + 2) * (n + 1) * n.choose m := by
  have h1 := Nat.add_one_mul_choose_eq (n + 1) (m + 1)
  have h2 := Nat.add_one_mul_choose_eq n m
  calc (m + 2) * (m + 1) * (n + 2).choose (m + 2)
      = (n + 1 + 1).choose (m + 1 + 1) * (m + 1 + 1) * (m + 1) := by ring
    _ = (n + 2) * ((n + 1).choose (m + 1) * (m + 1)) := by rw [← h1]; ring
    _ = (n + 2) * (n + 1) * n.choose m := by rw [← h2]; ring

/-- If `2ˢ ∣ k (k - 1) X` with `k ≥ 3`, then `2ˢ ∣ X 2ᵏ⁻²`. -/
private lemma two_pow_dvd_of_dvd_mul {s k X : ℕ} (hk : 3 ≤ k) (h : 2 ^ s ∣ k * (k - 1) * X) :
    2 ^ s ∣ X * 2 ^ (k - 2) := by
  obtain ⟨j, o, ho, hjo⟩ := Nat.exists_eq_two_pow_mul_odd (n := k * (k - 1))
    (Nat.mul_ne_zero (by omega) (by omega))
  have hjk : 2 ^ j ≤ k := by
    have hdvd : 2 ^ j ∣ k * (k - 1) := ⟨o, hjo⟩
    rcases Nat.even_or_odd k with hke | hko
    · have hodd : Odd (k - 1) := by
        obtain ⟨r, hr⟩ := hke; exact ⟨r - 1, by omega⟩
      have hc : Nat.Coprime (2 ^ j) (k - 1) := (Nat.coprime_two_left.mpr hodd).pow_left j
      exact Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_right hdvd)
    · have hc : Nat.Coprime (2 ^ j) k := (Nat.coprime_two_left.mpr hko).pow_left j
      exact (Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_left hdvd)).trans (by omega)
  have hj : j ≤ k - 2 := by
    by_contra hcon
    have h1 : 2 ^ (k - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : k - 2 < 2 ^ (k - 2) := Nat.lt_two_pow_self
    have h3 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      rw [← pow_succ']; congr 1; omega
    omega
  rw [hjo, mul_assoc] at h
  have hco : Nat.Coprime (2 ^ s) o := (Nat.coprime_two_left.mpr ho).pow_left s
  have h' : 2 ^ s ∣ 2 ^ j * X := by
    have : 2 ^ s ∣ o * (2 ^ j * X) := by
      rw [show o * (2 ^ j * X) = 2 ^ j * (o * X) by ring]; exact h
    exact hco.dvd_of_dvd_mul_left this
  exact h'.trans (by rw [mul_comm]; exact mul_dvd_mul_left X (pow_dvd_pow 2 hj))

/-- For even `c ≠ 0` and a prime `p ≥ 5`, the second coordinate of `(c + ω)ᵖ` differs from
that of `ωᵖ`. -/
private lemma im_pow_ne_of_even {c : ℤ} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hc : Even c)
    (hc0 : c ≠ 0) : ((⟨c, 1⟩ : E) ^ p).im ≠ (om ^ p).im := by
  intro h
  rw [im_pow_eq_sum, ← Finset.sum_range_add_sum_Ico _ (show 3 ≤ p + 1 by omega)] at h
  set T := ∑ k ∈ Finset.Ico 3 (p + 1), (p.choose k : ℤ) * c ^ k * (om ^ (p + 2 * k)).im with hT
  have h' : (p : ℤ) * c * (om ^ (p + 2)).im + (p.choose 2 : ℤ) * c ^ 2 * (om ^ (p + 4)).im +
      T = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    norm_num at h
    linarith
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h3 : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega
  obtain ⟨c₁, rfl⟩ := hc
  have hcc : c₁ + c₁ = 2 * c₁ := by ring
  rw [hcc] at h' hT hc0
  have hc₁ : c₁ ≠ 0 := by intro h0; apply hc0; rw [h0]; ring
  -- Every term of the tail is divisible by `c²`.
  have tail_sq : (2 * c₁) ^ 2 ∣ T := by
    rw [hT]
    refine Finset.dvd_sum fun k hk => ?_
    have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
  rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3
  · -- The linear term vanishes and the quadratic term dominates `2`-adically.
    rw [(im_om_pow_of_mod).1 (by omega), (im_om_pow_of_mod).2.2 (by omega)] at h'
    obtain ⟨s, q, hq, hpq⟩ := Nat.exists_eq_two_pow_mul_odd (n := p - 1) (by omega)
    have tail : 2 ^ s * (2 * c₁) ^ 2 ∣ T := by
      rw [hT]
      refine Finset.dvd_sum fun k hk => ?_
      obtain ⟨hk3, hkp⟩ := Finset.mem_Ico.mp hk
      have hstep : 2 ^ s ∣ k * (k - 1) * p.choose k := by
        obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        rw [show m + 2 - 1 = m + 1 by omega, choose_two_step]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨q, by omega⟩ _) _
      have hX : (2 : ℤ) ^ s ∣ (p.choose k : ℤ) * 2 ^ (k - 2) := by
        exact_mod_cast two_pow_dvd_of_dvd_mul hk3 hstep
      have hsplit : (p.choose k : ℤ) * (2 * c₁) ^ k * (om ^ (p + 2 * k)).im =
          ((p.choose k : ℤ) * 2 ^ (k - 2)) * ((2 * c₁) ^ 2 * (c₁ ^ (k - 2) *
            (om ^ (p + 2 * k)).im)) := by
        rw [show k = (k - 2) + 2 by omega, pow_add, mul_pow]
        simp only [show k - 2 + 2 - 2 = k - 2 by omega]
        ring
      rw [hsplit]
      exact mul_dvd_mul hX (dvd_mul_right _ _)
    obtain ⟨W, hW⟩ := tail
    have h2 : (2 * (p.choose 2 : ℤ)) = p * (p - 1) := by
      obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
      have h := choose_two_step n 0
      simp only [Nat.choose_zero_right, mul_one, zero_add] at h
      have h' : ((2 * 1 * (n + 2).choose 2 : ℕ) : ℤ) = ((n + 2) * (n + 1) : ℕ) := by rw [h]
      push_cast at h' ⊢
      linear_combination h'
    have hsq : ((2 * c₁) ^ 2 : ℤ) ≠ 0 := pow_ne_zero _ hc0
    have hC : (p.choose 2 : ℤ) = 2 ^ s * W := by
      apply mul_right_cancel₀ hsq
      linear_combination -h' + hW
    have hpq' : (p : ℤ) - 1 = 2 ^ s * q := by
      have : ((p - 1 : ℕ) : ℤ) = ((2 ^ s * q : ℕ) : ℤ) := by rw [hpq]
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at this
      exact this
    have hWq : 2 * W = p * q := by
      apply mul_left_cancel₀ (pow_ne_zero s (by norm_num : (2 : ℤ) ≠ 0))
      linear_combination (-2) * hC + h2 + (p : ℤ) * hpq'
    have hodd' : Odd ((p : ℤ) * q) := (by exact_mod_cast hodd : Odd (p : ℤ)).mul
      (by exact_mod_cast hq)
    exact (Int.not_even_iff_odd.mpr hodd') ⟨W, by rw [← hWq]; ring⟩
  · -- The linear term `p c` has the smallest `2`-adic valuation.
    rw [(im_om_pow_of_mod).2.1 (by omega), (im_om_pow_of_mod).1 (by omega)] at h'
    obtain ⟨W, hW⟩ := tail_sq
    have hpc : (p : ℤ) = -(2 * c₁) * W := by
      apply mul_right_cancel₀ (show (2 * c₁ : ℤ) ≠ 0 by omega)
      linear_combination h' - hW
    have : Even (p : ℤ) := ⟨-c₁ * W, by rw [hpc]; ring⟩
    exact (Int.not_even_iff_odd.mpr (by exact_mod_cast hodd)) this

/-- The symmetry `c ↦ 1 - c` keeps the second coordinate of an odd power. -/
private lemma im_pow_one_sub (c : ℤ) {p : ℕ} (hp : Odd p) :
    ((⟨1 - c, 1⟩ : E) ^ p).im = ((⟨c, 1⟩ : E) ^ p).im := by
  have hz : (⟨1 - c, 1⟩ : E) = -star (⟨c, 1⟩ : E) := by ext <;> simp; ring
  rw [hz, hp.neg_pow, ← star_pow, im_neg, im_star, neg_neg]

/-- For a prime `p ≥ 5`, the second coordinate of `(c + ω)ᵖ` is `±1` only for `c = 0, 1`. -/
private lemma im_pow_eq_unit {c : ℤ} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h : ((⟨c, 1⟩ : E) ^ p).im = 1 ∨ ((⟨c, 1⟩ : E) ^ p).im = -1) : c = 0 ∨ c = 1 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h3 : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega
  have hom : (om ^ p).im = 1 ∨ (om ^ p).im = -1 := by
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h1
    · exact Or.inl ((im_om_pow_of_mod).2.1 h1)
    · exact Or.inr ((im_om_pow_of_mod).2.2 h1)
  have heq : ((⟨c, 1⟩ : E) ^ p).im = (om ^ p).im := by
    obtain ⟨k, hk⟩ := im_pow_sub_dvd c hp
    have hp' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
    rcases h with h | h <;> rcases hom with h' | h' <;> rw [h, h'] at hk ⊢ <;>
      (exfalso; rcases lt_trichotomy k 0 with hk0 | hk0 | hk0 <;> nlinarith)
  rcases Int.even_or_odd c with hc | hc
  · by_contra hne
    exact im_pow_ne_of_even hp hp5 hc (by omega) heq
  · by_contra hne
    have hc' : Even (1 - c) := by
      obtain ⟨r, hr⟩ := hc; exact ⟨-r, by rw [hr]; ring⟩
    exact im_pow_ne_of_even hp hp5 hc' (by omega) (by rw [im_pow_one_sub c hodd, heq])

end Eisenstein

/-- The prime case: `a² - a + 1 = Yᵖ` for a prime `p ≥ 5`. -/
private theorem prime_case {a Y : ℤ} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h : a ^ 2 - a + 1 = Y ^ p) : a = 0 ∨ a = 1 := by
  obtain ⟨u, g, hg⟩ := exists_unit_mul_pow (by omega : 2 ≤ p) h
  have h6 := unit_pow_six u
  have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega
  -- Every unit is a `p`-th power, since `p` is prime to `6`.
  obtain ⟨v, hv⟩ : ∃ v : E, v ^ p = u := by
    rcases (by omega : p % 6 = 1 ∨ p % 6 = 5) with h1 | h1
    · refine ⟨u, ?_⟩
      rw [← Nat.div_add_mod p 6, h1, pow_add, pow_mul, h6, one_pow, one_mul, pow_one]
    · refine ⟨(u : E) ^ 5, ?_⟩
      rw [← pow_mul, show 5 * p = 6 * (5 * (p / 6) + 4) + 1 by omega, pow_add, pow_mul, h6,
        one_pow, one_mul, pow_one]
  have hγ : (v * g) ^ p = ⟨a, 1⟩ := by rw [mul_pow, hv, hg]
  have hdvd : (v * g).im ∣ 1 := by
    have := im_dvd_im_pow (v * g) p
    rwa [hγ] at this
  have hγn : (v * g).norm ^ p = a ^ 2 - a + 1 := by rw [← map_pow, hγ, norm_mk]; ring
  have finish (hn : (v * g).norm = 1) : a = 0 ∨ a = 1 := by
    rw [hn, one_pow] at hγn
    have : a * (a - 1) = 0 := by linear_combination -hγn
    rcases mul_eq_zero.mp this with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  rcases hγdef : v * g with ⟨c, d⟩
  rw [hγdef] at hdvd hγ finish
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with hd | hd
  · subst hd
    apply finish
    rcases im_pow_eq_unit hp hp5 (Or.inl (by rw [hγ])) with rfl | rfl <;> rw [norm_mk] <;> norm_num
  · subst hd
    have hs : (star (⟨c, -1⟩ : E)) = ⟨c + 1, 1⟩ := by ext <;> simp
    have hsp : ((⟨c + 1, 1⟩ : E) ^ p).im = -1 := by
      rw [← hs, ← star_pow, hγ, QuadraticAlgebra.im_star]
    apply finish
    rw [← QuadraticAlgebra.norm_star, hs]
    rcases im_pow_eq_unit hp hp5 (Or.inr hsp) with h0 | h0 <;> rw [norm_mk, h0] <;> norm_num

private lemma cube_mk (s t : ℤ) :
    (⟨s, t⟩ : E) ^ 3 = ⟨s ^ 3 - 3 * s * t ^ 2 + t ^ 3, 3 * s ^ 2 * t - 3 * s * t ^ 2⟩ := by
  ext <;> simp [pow_succ] <;> ring

private lemma mk_mul_mk' (x y A B : ℤ) :
    (⟨x, y⟩ * ⟨A, B⟩ : E) = ⟨x * A - y * B, x * B + y * A - y * B⟩ := by
  ext <;> simp <;> ring

/-- The cube case: `a² - a + 1 = Y³`. -/
private theorem cube_case {a Y : ℤ} (h : a ^ 2 - a + 1 = Y ^ 3) :
    a = 0 ∨ a = 1 ∨ a = -18 ∨ a = 19 := by
  obtain ⟨u, g, hg⟩ := exists_unit_mul_pow (by norm_num : 2 ≤ 3) h
  obtain ⟨x, y, hu, hxy⟩ := unit_cases u
  rcases hgd : g with ⟨s, t⟩
  rw [hu, hgd, cube_mk, mk_mul_mk', QuadraticAlgebra.mk.injEq] at hg
  obtain ⟨hre, him⟩ := hg
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exfalso
    have : (3 : ℤ) ∣ 1 := ⟨s * t * (s - t), by linear_combination -him⟩
    omega
  · exfalso
    have : (3 : ℤ) ∣ 1 := ⟨-(s * t * (s - t)), by linear_combination -him⟩
    omega
  · obtain ⟨U, V, hU, hV, hth⟩ : ∃ U V : ℤ, t = U ∧ s = V ∧ U ^ 3 - 3 * U * V ^ 2 + V ^ 3 = 1 :=
      ⟨t, s, rfl, rfl, by linear_combination him⟩
    rcases thue hth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> subst hU hV <;> norm_num at hre <;> omega
  · obtain ⟨U, V, hU, hV, hth⟩ : ∃ U V : ℤ, t = -U ∧ s = -V ∧
        U ^ 3 - 3 * U * V ^ 2 + V ^ 3 = 1 :=
      ⟨-t, -s, by ring, by ring, by linear_combination him⟩
    rcases thue hth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> subst hU hV <;> norm_num at hre <;> omega
  · obtain ⟨U, V, hU, hV, hth⟩ : ∃ U V : ℤ, s = U ∧ t = V ∧ U ^ 3 - 3 * U * V ^ 2 + V ^ 3 = 1 :=
      ⟨s, t, rfl, rfl, by linear_combination him⟩
    rcases thue hth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> subst hU hV <;> norm_num at hre <;> omega
  · obtain ⟨U, V, hU, hV, hth⟩ : ∃ U V : ℤ, s = -U ∧ t = -V ∧
        U ^ 3 - 3 * U * V ^ 2 + V ^ 3 = 1 :=
      ⟨-s, -t, by ring, by ring, by linear_combination him⟩
    rcases thue hth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> subst hU hV <;> norm_num at hre <;> omega

/-- The square case: `a² - a + 1 = Y²`. -/
private theorem square_case {a Y : ℤ} (h : a ^ 2 - a + 1 = Y ^ 2) : a = 0 ∨ a = 1 := by
  have h' : (2 * Y - (2 * a - 1)) * (2 * Y + (2 * a - 1)) = 3 := by
    linear_combination (-4) * h
  have hd : (2 * Y - (2 * a - 1)) ∣ 3 := ⟨_, h'.symm⟩
  have hle : (2 * Y - (2 * a - 1)).natAbs ≤ 3 :=
    Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  have hb : -3 ≤ 2 * Y - (2 * a - 1) ∧ 2 * Y - (2 * a - 1) ≤ 3 := by omega
  obtain ⟨hb1, hb2⟩ := hb
  generalize hD : 2 * Y - (2 * a - 1) = D at h' hb1 hb2
  interval_cases D <;> omega

/-- The positive solutions of `a² - a + 1 = yⁿ` with `n ≥ 3`. -/
private theorem pow_case {a : ℤ} {y n : ℕ} (hn : 3 ≤ n) (ha : 1 ≤ a)
    (h : a ^ 2 - a + 1 = (y : ℤ) ^ n) : (a = 1 ∧ y = 1) ∨ (n = 3 ∧ a = 19 ∧ y = 7) := by
  have hy1 (ha1 : a = 1) : y = 1 := by
    have h1 : (y : ℤ) ^ n = 1 := by rw [← h, ha1]; norm_num
    have h1' : y ^ n = 1 := by exact_mod_cast h1
    rcases pow_eq_one_iff.mp h1' with h' | h'
    · exact h'
    · omega
  have trivial (h01 : a = 0 ∨ a = 1) : (a = 1 ∧ y = 1) ∨ (n = 3 ∧ a = 19 ∧ y = 7) := by
    have ha1 : a = 1 := by omega
    exact Or.inl ⟨ha1, hy1 ha1⟩
  by_cases h2 : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h2
    exact trivial (square_case (Y := (y : ℤ) ^ k) (by rw [h, ← pow_mul, mul_comm]))
  by_cases h3 : 3 ∣ n
  · obtain ⟨k, rfl⟩ := h3
    rcases cube_case (Y := (y : ℤ) ^ k) (by rw [h, ← pow_mul, mul_comm]) with h0 | h0 | h0 | h0
    · exact trivial (Or.inl h0)
    · exact trivial (Or.inr h0)
    · omega
    · right
      have h7 : ((y : ℤ) ^ k) ^ 3 = 7 ^ 3 := by rw [← pow_mul, mul_comm, ← h, h0]; norm_num
      have h7n : (y ^ k) ^ 3 = 7 ^ 3 := by exact_mod_cast h7
      have h7' : y ^ k = 7 := Nat.pow_left_injective (by norm_num : 3 ≠ 0) h7n
      obtain ⟨hy, hk⟩ := (Nat.Prime.pow_eq_iff (by decide : Nat.Prime 7)).mp h7'
      exact ⟨by omega, h0, hy⟩
  · have hn1 : n ≠ 1 := by omega
    have hp := Nat.minFac_prime hn1
    obtain ⟨k, hk⟩ := Nat.minFac_dvd n
    have hp2 : n.minFac ≠ 2 := fun he => h2 (he ▸ Nat.minFac_dvd n)
    have hp3 : n.minFac ≠ 3 := fun he => h3 (he ▸ Nat.minFac_dvd n)
    have hp4 : n.minFac ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
    have hp5 : 5 ≤ n.minFac := by have := hp.two_le; omega
    exact trivial (prime_case (Y := (y : ℤ) ^ k) hp hp5 (by rw [h, ← pow_mul, mul_comm, ← hk]))

end MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted.LebesgueNagellThree

namespace MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted

/-- **Coprime solutions of $x^2 + 3 = 4y^n$.** For natural numbers $n$, $x$ and $y$, the
conditions $n \ge 3$, $x \ge 1$, $y \ge 1$, $\gcd(x, y) = 1$ and $x^2 + 3 = 4y^n$ hold if and only
if $n \ge 3$ and either $x = y = 1$ or $(n, x, y) = (3, 37, 7)$ (Luca–Tengely–Togbé).

Source: F. Luca, Sz. Tengely, and A. Togbé, "On the Diophantine equation x² + C = 4yⁿ",
Theorem 1.1, as quoted in Abderrahim Makki Naciri, "A Note on Sylvester's Sequence", Theorem 1,
equation with C = 3. -/
public theorem lebesgue_nagell_three_solutions_iff
    (n x y : ℕ) :
    (3 ≤ n ∧ 1 ≤ x ∧ 1 ≤ y ∧ Nat.Coprime x y ∧
        x ^ 2 + 3 = 4 * y ^ n) ↔
      (3 ≤ n ∧ ((x = 1 ∧ y = 1) ∨ (n = 3 ∧ x = 37 ∧ y = 7))) := by
  constructor
  · rintro ⟨hn, hx, hy, -, h⟩
    refine ⟨hn, ?_⟩
    -- `x` is odd, so `x = 2a - 1` with `a ≥ 1`.
    have hodd : x % 2 = 1 := by
      rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
      · subst hk
        have h4 : (k + k) ^ 2 + 3 = 4 * (k * k) + 3 := by ring
        omega
      · omega
    set a : ℤ := ((x : ℤ) + 1) / 2 with ha_def
    have hxa : (x : ℤ) = 2 * a - 1 := by omega
    have ha : 1 ≤ a := by omega
    have heq : a ^ 2 - a + 1 = (y : ℤ) ^ n := by
      have hz : ((x : ℤ)) ^ 2 + 3 = 4 * (y : ℤ) ^ n := by exact_mod_cast h
      rw [hxa] at hz
      have h4 : (4 : ℤ) * (a ^ 2 - a + 1) = 4 * (y : ℤ) ^ n := by linear_combination hz
      exact mul_left_cancel₀ (by norm_num) h4
    rcases LebesgueNagellThree.pow_case hn ha heq with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · left; exact ⟨by omega, h2⟩
    · right; exact ⟨h1, by omega, h3⟩
  · rintro ⟨hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨hn, le_rfl, le_rfl, Nat.coprime_one_left 1, by simp⟩
    · exact ⟨hn, by norm_num, by norm_num, by decide, by norm_num⟩

end MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted
