/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

open scoped BigOperators

private noncomputable def xpoly (n k : ℚ) : ℚ :=
  (-58 - 392*n - 1042*n^2 - 1364*n^3 - 880*n^4 - 224*n^5)
  + k*(207/2 + 1113/2*n + 1107*n^2 + 966*n^3 + 312*n^4)
  + k^2*(-147/2 - 297*n - 396*n^2 - 174*n^3)
  + k^3*(24 + 66*n + 45*n^2)
  + k^4*(-3 - 9/2*n)

private noncomputable def npoly (n k : ℚ) : ℚ :=
  (n+1)^2 * ((2*n+2)*(2*n+1))^3
  + 3*(3*n+1)*(3*n+2)*((2*n+2-k)^3*((2*n+1-k)^3))

private lemma gosper_identity (n k : ℚ) :
    -((2*n+2-k)^3) * xpoly n (k+1) - k^3 * xpoly n k = npoly n k := by
  unfold xpoly npoly
  ring

private noncomputable def Fq (n k : ℕ) : ℚ :=
  (-1 : ℚ)^k * ((Nat.choose (2*n) k : ℕ) : ℚ)^3

private lemma Fq_eq_zero_of_lt (n k : ℕ) (h : 2 * n < k) : Fq n k = 0 := by
  unfold Fq
  have hh : Nat.choose (2*n) k = 0 := Nat.choose_eq_zero_of_lt h
  rw [hh]
  simp

private noncomputable def Gq (n k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k * (((2 * n + 2).choose k : ℚ) * k / ((2 * (n : ℚ) + 2) * (2 * n + 1))) ^ 3 *
    xpoly n k

/-- If `a = m + 1` in `ℕ`, then the rational cast of `a !` equals `(m + 1) * m !`. -/
private lemma cast_factorial_of_eq_succ {a m : ℕ} (h : a = m + 1) :
    ((Nat.factorial a : ℕ) : ℚ) = ((m : ℚ) + 1) * ((Nat.factorial m : ℕ) : ℚ) := by
  rw [h, Nat.factorial_succ]
  push_cast
  ring

private noncomputable def Sq (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (2*n+1), Fq n k

private noncomputable def Dq (n : ℕ) : ℚ :=
  (-1 : ℚ)^n * (Nat.factorial (3*n) : ℚ) / ((Nat.factorial n : ℚ)^3)

private lemma key_identity (n k : ℕ) :
    ((n : ℚ)+1)^2 * Fq (n+1) k + 3*(3*(n : ℚ)+1)*(3*(n : ℚ)+2) * Fq n k
      = Gq n (k+1) - Gq n k := by
  -- In both binomial recurrences, the coefficient vanishes whenever the natural
  -- subtraction truncates. Thus the same rational identities hold at every index.
  have hsub (m : ℕ) : ((m.choose k * (m - k) : ℕ) : ℚ) =
      (m.choose k : ℚ) * ((m : ℚ) - k) := by
    rcases le_or_gt k m with h | h
    · rw [Nat.cast_mul, Nat.cast_sub h]
    · simp [Nat.choose_eq_zero_of_lt h]
  have h₁ := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq (2 * n) k)
  have h₂ := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq (2 * n + 1) k)
  have hnext := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq (2 * n + 2) k)
  rw [hsub] at h₁ h₂ hnext
  push_cast at h₁ h₂ hnext
  -- Factor the same normalized binomial coefficient out of all four terms.
  let d := (2 * (n : ℚ) + 2) * (2 * n + 1)
  have hd : d ≠ 0 := by unfold d; positivity
  let r := ((2 * n + 2).choose k : ℚ) / d
  have hhigh : ((2 * n + 2).choose k : ℚ) = r * d := (div_mul_cancel₀ _ hd).symm
  have hlow : ((2 * n).choose k : ℚ) = r * ((2 * n + 2 - k) * (2 * n + 1 - k)) := by
    unfold r
    rw [div_mul_eq_mul_div, eq_div_iff hd]
    unfold d
    linear_combination (2 * (n : ℚ) + 2) * h₁ + (2 * (n : ℚ) + 1 - k) * h₂
  calc
    _ = (-1 : ℚ) ^ k * r ^ 3 * npoly n k := by
      unfold Fq npoly
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, hhigh, hlow]
      unfold d
      ring
    _ = _ := by
      unfold Gq
      rw [← gosper_identity, pow_succ (-1 : ℚ), Nat.cast_add, Nat.cast_one, hnext]
      unfold r d
      ring

private lemma Sq_recurrence (n : ℕ) :
    ((n : ℚ)+1)^2 * Sq (n+1) + 3*(3*(n : ℚ)+1)*(3*(n : ℚ)+2) * Sq n = 0 := by
  have h2 : 2*(n+1)+1 = 2*n+3 := by omega
  unfold Sq
  rw [h2]
  have hF1 : Fq n (2*n+1) = 0 := Fq_eq_zero_of_lt n _ (by omega)
  have hF2 : Fq n (2*n+2) = 0 := Fq_eq_zero_of_lt n _ (by omega)
  have hsum : ∑ k ∈ Finset.range (2*n+3), Fq n k = ∑ k ∈ Finset.range (2*n+1), Fq n k := by
    have e1 : 2*n+3 = (2*n+2)+1 := by omega
    have e2 : 2*n+2 = (2*n+1)+1 := by omega
    rw [e1, Finset.sum_range_succ, e2, Finset.sum_range_succ, hF1, hF2, add_zero, add_zero]
  have hH : (∑ k ∈ Finset.range (2*n+3),
      (((n:ℚ)+1)^2 * Fq (n+1) k + 3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2) * Fq n k))
      = ((n:ℚ)+1)^2 * (∑ k ∈ Finset.range (2*n+3), Fq (n+1) k)
        + 3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2) * (∑ k ∈ Finset.range (2*n+3), Fq n k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum] at hH
  have htel : (∑ k ∈ Finset.range (2*n+3),
      (((n:ℚ)+1)^2 * Fq (n+1) k + 3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2) * Fq n k)) = 0 := by
    have hterm : ∀ k ∈ Finset.range (2*n+3),
        (((n:ℚ)+1)^2 * Fq (n+1) k + 3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2) * Fq n k)
        = (Gq n (k+1) - Gq n k) := fun k _ => key_identity n k
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_range_sub]
    have g0 : Gq n 0 = 0 := by simp [Gq]
    have g3 : Gq n (2*n+3) = 0 := by simp [Gq]
    rw [g3, g0, sub_zero]
  rw [htel] at hH
  linarith

private lemma Dq_recurrence (n : ℕ) :
    ((n : ℚ)+1)^2 * Dq (n+1) + 3*(3*(n : ℚ)+1)*(3*(n : ℚ)+2) * Dq n = 0 := by
  unfold Dq
  have hfact : ∀ m : ℕ, ((Nat.factorial m : ℕ) : ℚ) ≠ 0 := fun m =>
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h1 : ((Nat.factorial (3*(n+1)) : ℕ):ℚ) =
      ((3*(n:ℚ)+3)*(3*(n:ℚ)+2)*(3*(n:ℚ)+1)) * ((Nat.factorial (3*n) : ℕ):ℚ) := by
    rw [cast_factorial_of_eq_succ (m := 3*n+2) (by omega),
      cast_factorial_of_eq_succ (m := 3*n+1) rfl, cast_factorial_of_eq_succ (m := 3*n) rfl]
    push_cast
    ring
  have h2 : ((Nat.factorial (n+1) : ℕ):ℚ) = ((n:ℚ)+1) * ((Nat.factorial n : ℕ):ℚ) :=
    cast_factorial_of_eq_succ rfl
  have hneg : (-1:ℚ)^(n+1) = -(-1:ℚ)^n := by rw [pow_succ]; ring
  rw [h1, h2, hneg]
  have hn1 : ((n:ℚ)+1) ≠ 0 := by positivity
  field_simp
  ring

private lemma Sq_eq_Dq (n : ℕ) : Sq n = Dq n := by
  induction n with
  | zero =>
    have hS0 : Sq 0 = 1 := by
      have hr : Finset.range (2*0+1) = {0} := by decide
      unfold Sq
      rw [hr, Finset.sum_singleton]
      unfold Fq
      simp
    have hD0 : Dq 0 = 1 := by
      unfold Dq
      simp
    rw [hS0, hD0]
  | succ k ih =>
    have hS := Sq_recurrence k
    have hD := Dq_recurrence k
    have h2 : ((k:ℚ)+1)^2 * (Sq (k+1) - Dq (k+1)) = 0 := by
      have hS' := hS
      rw [ih] at hS'
      linear_combination hS' - hD
    have hne : ((k:ℚ)+1)^2 ≠ 0 := by positivity
    have h3 : Sq (k+1) - Dq (k+1) = 0 := (mul_eq_zero.mp h2).resolve_left hne
    exact sub_eq_zero.mp h3

private lemma choose_prod_eq (n : ℕ) :
    ((Nat.choose (2*n) n : ℕ) : ℚ) * ((Nat.choose (3*n) (2*n) : ℕ) : ℚ)
      = (Nat.factorial (3*n) : ℚ) / ((Nat.factorial n : ℚ)^3) := by
  have h1 : Nat.choose (2*n) n * Nat.factorial n * Nat.factorial n = Nat.factorial (2*n) := by
    have hle : n ≤ 2*n := Nat.le_mul_of_pos_left n (by omega)
    have h := Nat.choose_mul_factorial_mul_factorial hle
    have hsub : 2*n - n = n := by omega
    rwa [hsub] at h
  have h2 : Nat.choose (3*n) (2*n) * Nat.factorial (2*n) * Nat.factorial n
      = Nat.factorial (3*n) := by
    have hle : 2*n ≤ 3*n := by omega
    have h := Nat.choose_mul_factorial_mul_factorial hle
    have hsub : 3*n - 2*n = n := by omega
    rwa [hsub] at h
  have hfact : ∀ m : ℕ, ((Nat.factorial m : ℕ) : ℚ) ≠ 0 := fun m =>
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h1q : ((Nat.choose (2*n) n : ℕ) : ℚ) * (Nat.factorial n : ℚ) * (Nat.factorial n : ℚ)
      = (Nat.factorial (2*n) : ℚ) := by exact_mod_cast h1
  have h2q : ((Nat.choose (3*n) (2*n) : ℕ) : ℚ) * (Nat.factorial (2*n) : ℚ) * (Nat.factorial n : ℚ)
      = (Nat.factorial (3*n) : ℚ) := by exact_mod_cast h2
  field_simp
  linear_combination (((Nat.choose (3*n) (2*n) : ℕ) : ℚ) * (Nat.factorial n : ℚ)) * h1q + h2q

/-- **Dixon's alternating cubic binomial sum.** For every natural number $n$,
$\sum_{k=0}^{2n} (-1)^k \binom{2n}{k}^3 = (-1)^n \binom{2n}{n} \binom{3n}{2n}$.

Mikić attributes the identity to A. C. Dixon, "On the sum of the cubes of the
coefficients in a certain expansion by the binomial theorem", Messenger of
Mathematics 20 (1891), 79--80. This is the specialization of Dixon's three-parameter
identity in which all three parameters equal $n$; the three-parameter identity is not stated.

Proves `Wanted` entry `dixon_alternating_cubic_binomial_sum`.

Source: Jovan Mikić, "A Method For Examining Divisibility Properties Of Some
Binomial Sums", Journal of Integer Sequences 21 (2018), Article 18.8.7,
<https://cs.uwaterloo.ca/journals/JIS/VOL21/Mikic/mikic25.tex>,
equation (2.0.1), lines 119--124. Source file SHA-256
`6a6fc0f14a3e02c8d5cbbbb626412ac1151d9853c1ebf6ce8860b8b98d4306a2`,
canonical source-span SHA-256
`8511f3d8adc6b3c69d4bcc08bd4f88b9c62c93b1ff2fd0c01dd3fe720b7df3a2`.
-/
theorem dixon_alternating_cubic_binomial_sum (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1),
      (-1 : ℤ) ^ k * (Nat.choose (2 * n) k : ℤ) ^ 3 =
      (-1 : ℤ) ^ n * (Nat.choose (2 * n) n : ℤ) *
        (Nat.choose (3 * n) (2 * n) : ℤ) := by
  have hQ := Sq_eq_Dq n
  have hSQ : ((∑ k ∈ Finset.range (2*n+1), (-1:ℤ)^k * ((Nat.choose (2*n) k : ℤ))^3 : ℤ) : ℚ)
      = Sq n := by
    unfold Sq Fq
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hDQ : (((-1:ℤ)^n * (Nat.choose (2*n) n : ℤ) * (Nat.choose (3*n) (2*n) : ℤ) : ℤ) : ℚ)
      = Dq n := by
    unfold Dq
    have h := choose_prod_eq n
    push_cast
    linear_combination (-1:ℚ)^n * h
  have hcast : ((∑ k ∈ Finset.range (2*n+1), (-1:ℤ)^k * ((Nat.choose (2*n) k : ℤ))^3 : ℤ) : ℚ)
      = (((-1:ℤ)^n * (Nat.choose (2*n) n : ℤ) * (Nat.choose (3*n) (2*n) : ℤ) : ℤ) : ℚ) := by
    rw [hSQ, hDQ, hQ]
  exact_mod_cast hcast

end MetaMathlibExt
