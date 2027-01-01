/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.FibonacciLucasPolynomialPell
import MathlibExt.NumberTheory.Recurrences.OddFibonacciLucasPell

/-!
# Polynomial and integer values of Fibonacci and Lucas generating functions

This module characterizes when the generating functions `t / (1 - a * X * t - b * t ^ 2)` and
`(2 - a * X * t) / (1 - a * X * t - b * t ^ 2)` take values in `ℤ[X]` for a rational function
`t ∈ ℚ(X)` when `0 < a`, `0 < b`, and `b ∣ a`. It also characterizes all rational numbers `q` at
which `(2 - a * q) / (1 - a * q - b * q ^ 2)` is an integer.

The Fibonacci polynomial classification reduces a reduced integer polynomial representative of `q`
via polynomial descent along two recurrence steps. The Lucas classifications complete the square
to an odd Pell equation over `ℚ[X]` (via `fibLucasPoly_of_pell_eq`) and over `ℤ` (via
`fibLucas_odd_of_pell_eq`), and split on the four sign combinations of the resulting solutions.

## References

* Yuji Tsuno, *Polynomial Values with Integer Coefficients for the Generating Functions of
  Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024), no. 2, 157–172,
  Theorems 1.2, 1.3, and 1.5.
-/

namespace MetaMathlibExt

open Polynomial

local notation "𝔽[" a ", " b "]" =>
  generalizedFibonacciPolynomial 0 1 (C ((a : ℕ) : ℤ) * X) (C ((b : ℕ) : ℤ))

local notation "𝕃[" a ", " b "]" =>
  generalizedFibonacciPolynomial 2 (C ((a : ℕ) : ℤ) * X) (C ((a : ℕ) : ℤ) * X) (C ((b : ℕ) : ℤ))

local notation:max "ι" p:max => algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.map (Int.castRingHom ℚ) p)

namespace FibPolyGenFun

private lemma iota_C_int (z : ℤ) : (ι (C z) : RatFunc ℚ) = (z : RatFunc ℚ) := by
  rw [Polynomial.map_C, eq_intCast, RatFunc.algebraMap_C, map_intCast]

private lemma iota_C_nat (n : ℕ) : (ι (C (n : ℤ)) : RatFunc ℚ) = (n : RatFunc ℚ) := by
  rw [iota_C_int, Int.cast_natCast]

private lemma iota_X : (ι X : RatFunc ℚ) = RatFunc.X := by
  rw [Polynomial.map_X, RatFunc.algebraMap_X]

private lemma iota_sub (p q : ℤ[X]) : (ι (p - q) : RatFunc ℚ) = ι p - ι q := by
  rw [Polynomial.map_sub, map_sub]

private lemma iota_mul (p q : ℤ[X]) : (ι (p * q) : RatFunc ℚ) = ι p * ι q := by
  rw [Polynomial.map_mul, map_mul]

private lemma iota_neg (p : ℤ[X]) : (ι (-p) : RatFunc ℚ) = -ι p := by
  rw [Polynomial.map_neg, map_neg]

private lemma iota_pow (p : ℤ[X]) (n : ℕ) : (ι (p ^ n) : RatFunc ℚ) = ι p ^ n := by
  rw [Polynomial.map_pow, map_pow]

private lemma iota_zero : (ι 0 : RatFunc ℚ) = 0 := by
  rw [Polynomial.map_zero, map_zero]

private lemma iota_two : (ι (2 : ℤ[X]) : RatFunc ℚ) = 2 := by
  simp only [Polynomial.map_ofNat, map_ofNat]

private lemma fib_eval_one_pos {a b : ℕ} (ha : 0 < a) (n : ℕ) :
    0 < (𝔽[a, b] (n + 1)).eval 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simpa [generalizedFibonacciPolynomial] using (by exact_mod_cast ha : (0 : ℤ) < a)
  | more n _ _ =>
    rw [show n + 2 + 1 = (n + 1) + 2 by rfl, generalizedFibonacciPolynomial_add_two]
    simp only [eval_add, eval_mul, eval_C, eval_X, mul_one]
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    have hb' : (0 : ℤ) ≤ b := Int.natCast_nonneg b
    positivity

private lemma fib_ne_zero {a b : ℕ} (ha : 0 < a) (n : ℕ) : 𝔽[a, b] (n + 1) ≠ 0 := by
  intro h
  have hp := fib_eval_one_pos (b := b) ha n
  rw [h, eval_zero] at hp
  exact lt_irrefl 0 hp

private lemma lucas_eval_one_pos {a b : ℕ} (ha : 0 < a) (n : ℕ) :
    0 < (𝕃[a, b] n).eval 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using (by exact_mod_cast ha : (0 : ℤ) < a)
  | more n _ _ =>
    rw [generalizedFibonacciPolynomial_add_two]
    simp only [eval_add, eval_mul, eval_C, eval_X, mul_one]
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    have hb' : (0 : ℤ) ≤ b := Int.natCast_nonneg b
    positivity

private lemma lucas_ne_zero {a b : ℕ} (ha : 0 < a) (n : ℕ) : 𝕃[a, b] n ≠ 0 := by
  intro h
  have hp := lucas_eval_one_pos (b := b) ha n
  rw [h, eval_zero] at hp
  exact lt_irrefl 0 hp

private lemma iota_ne_zero {p : ℤ[X]} (hp : p ≠ 0) : (ι p : RatFunc ℚ) ≠ 0 := by
  apply RatFunc.algebraMap_ne_zero
  intro h
  apply hp
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    (h.trans (Polynomial.map_zero _).symm)

private lemma fibPoly_cassini (a b n : ℕ) :
    𝔽[a, b] (n + 1) ^ 2 - 𝔽[a, b] n * 𝔽[a, b] (n + 2) = C ((-(b : ℤ)) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have r₁ := generalizedFibonacciPolynomial_add_two
      (0 : ℤ[X]) 1 (C (a : ℤ) * X) (C (b : ℤ)) n
    have r₂ := generalizedFibonacciPolynomial_add_two
      (0 : ℤ[X]) 1 (C (a : ℤ) * X) (C (b : ℤ)) (n + 1)
    change 𝔽[a, b] (n + 2) ^ 2 - 𝔽[a, b] (n + 1) * 𝔽[a, b] (n + 3) = C ((-(b : ℤ)) ^ (n + 1))
    rw [show n + 3 = (n + 1) + 2 by omega, pow_succ (-(b : ℤ)) n]
    rw [show C ((-(b : ℤ)) ^ n * -(b : ℤ)) = -C ((-(b : ℤ)) ^ n) * C (b : ℤ) by
      rw [C_mul, C_neg]; ring]
    linear_combination 𝔽[a, b] (n + 2) * r₁ - C (b : ℤ) * ih - 𝔽[a, b] (n + 1) * r₂

private lemma fibPoly_even_odd_dvd {a b : ℕ} (hba : b ∣ a) (r : ℕ) :
    C ((b : ℤ) ^ r) ∣ 𝔽[a, b] (2 * r) ∧ C ((b : ℤ) ^ r) ∣ 𝔽[a, b] (2 * r + 1) := by
  obtain ⟨c, hc⟩ := hba
  have hca : C (a : ℤ) * X = C (b : ℤ) * (C (c : ℤ) * X) := by
    rw [hc, Nat.cast_mul, C_mul]
    ring
  have hstep (r n : ℕ) (hx : C ((b : ℤ) ^ r) ∣ 𝔽[a, b] n)
      (hy : C ((b : ℤ) ^ r) ∣ 𝔽[a, b] (n + 1)) :
      C ((b : ℤ) ^ (r + 1)) ∣ 𝔽[a, b] (n + 2) := by
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨C (c : ℤ) * X * v + u, ?_⟩
    rw [generalizedFibonacciPolynomial_add_two, pow_succ', C_mul, hu, hv, hca]
    ring
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨he, ho⟩ := ih
    have he' := hstep r (2 * r) he ho
    have hdvd : C ((b : ℤ) ^ r) ∣ C ((b : ℤ) ^ (r + 1)) := by
      rw [pow_succ', C_mul]
      exact dvd_mul_left _ _
    have he'' : C ((b : ℤ) ^ r) ∣ 𝔽[a, b] (2 * r + 1 + 1) := dvd_trans hdvd he'
    have ho' := hstep r (2 * r + 1) ho he''
    exact ⟨by simpa only [Nat.mul_succ] using he', by simpa only [Nat.mul_succ] using ho'⟩

private lemma lucasPoly_eq (a b n : ℕ) :
    𝕃[a, b] n = 2 * 𝔽[a, b] (n + 1) - C (a : ℤ) * X * 𝔽[a, b] n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more n ih₀ ih₁ =>
    rw [generalizedFibonacciPolynomial_add_two, ih₀, ih₁,
      generalizedFibonacciPolynomial_add_two (0 : ℤ[X]) 1 _ _ (n + 1),
      generalizedFibonacciPolynomial_add_two (0 : ℤ[X]) 1 _ _ n]
    ring

private lemma lucasPoly_succ (a b n : ℕ) :
    2 * 𝕃[a, b] (n + 1) - C (a : ℤ) * X * 𝕃[a, b] n =
      ((C (a : ℤ) * X) ^ 2 + C (4 * (b : ℤ))) * 𝔽[a, b] n := by
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one =>
    change 2 * 𝕃[a, b] (0 + 2) - C (a : ℤ) * X * 𝕃[a, b] 1 = _
    simp only [generalizedFibonacciPolynomial_add_two, Nat.zero_add,
      generalizedFibonacciPolynomial_zero, generalizedFibonacciPolynomial_one]
    rw [C_mul, map_ofNat C 4]
    ring
  | more n ih₀ ih₁ =>
    rw [show n + 2 + 1 = (n + 1) + 2 by omega]
    simp only [generalizedFibonacciPolynomial_add_two] at ih₁ ⊢
    linear_combination C (a : ℤ) * X * ih₁ + C (b : ℤ) * ih₀

private lemma lucasPoly_cassini (a b n : ℕ) :
    𝕃[a, b] (n + 1) ^ 2 - 𝕃[a, b] n * 𝕃[a, b] (n + 2) =
      -((C (a : ℤ) * X) ^ 2 + C (4 * (b : ℤ))) * C ((-(b : ℤ)) ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, pow_zero, C_1, mul_one,
      generalizedFibonacciPolynomial_zero, generalizedFibonacciPolynomial_one,
      generalizedFibonacciPolynomial_add_two]
    rw [C_mul, map_ofNat C 4]
    ring
  | succ n ih =>
    have r₁ := generalizedFibonacciPolynomial_add_two
      (2 : ℤ[X]) (C (a : ℤ) * X) (C (a : ℤ) * X) (C (b : ℤ)) n
    have r₂ := generalizedFibonacciPolynomial_add_two
      (2 : ℤ[X]) (C (a : ℤ) * X) (C (a : ℤ) * X) (C (b : ℤ)) (n + 1)
    change 𝕃[a, b] (n + 2) ^ 2 - 𝕃[a, b] (n + 1) * 𝕃[a, b] (n + 3) =
      -((C (a : ℤ) * X) ^ 2 + C (4 * (b : ℤ))) * C ((-(b : ℤ)) ^ (n + 1))
    rw [show n + 3 = (n + 1) + 2 by omega, pow_succ (-(b : ℤ)) n]
    rw [show C ((-(b : ℤ)) ^ n * -(b : ℤ)) = -C ((-(b : ℤ)) ^ n) * C (b : ℤ) by
      rw [C_mul, C_neg]; ring]
    linear_combination 𝕃[a, b] (n + 2) * r₁ - C (b : ℤ) * ih - 𝕃[a, b] (n + 1) * r₂

private lemma fibPoly_add_eq_mul_lucasPoly_sub (a b : ℕ) {m n : ℕ} (hnm : n ≤ m) :
    𝔽[a, b] (m + n) = 𝔽[a, b] m * 𝕃[a, b] n - C ((-(b : ℤ)) ^ n) * 𝔽[a, b] (m - n) := by
  apply eq_sub_of_add_eq
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnm)
    simp only [pow_one, C_neg, Nat.succ_sub_one, generalizedFibonacciPolynomial_one]
    linear_combination generalizedFibonacciPolynomial_add_two
      (0 : ℤ[X]) 1 (C (a : ℤ) * X) (C (b : ℤ)) k
  | more n ih₀ ih₁ =>
    have h₀ := ih₀ (by omega)
    have h₁ := ih₁ (by omega)
    rw [← Nat.add_assoc] at h₁
    have hback := generalizedFibonacciPolynomial_add_two
      (0 : ℤ[X]) 1 (C (a : ℤ) * X) (C (b : ℤ)) (m - (n + 2))
    rw [show m - (n + 2) + 2 = m - n by omega,
      show m - (n + 2) + 1 = m - (n + 1) by omega] at hback
    have hL := generalizedFibonacciPolynomial_add_two
      (2 : ℤ[X]) (C (a : ℤ) * X) (C (a : ℤ) * X) (C (b : ℤ)) n
    rw [← Nat.add_assoc, generalizedFibonacciPolynomial_add_two, hL]
    simp only [pow_succ, C_mul, C_neg] at h₁ ⊢
    linear_combination C (a : ℤ) * X * h₁ + C (b : ℤ) * h₀ -
      (C ((-(b : ℤ)) ^ n) * C (b : ℤ)) * hback

private lemma two_mul_fibPoly_add (a b m n : ℕ) :
    2 * 𝔽[a, b] (m + n) = 𝔽[a, b] m * 𝕃[a, b] n + 𝕃[a, b] m * 𝔽[a, b] n := by
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one =>
    rw [lucasPoly_eq a b m]
    simp only [generalizedFibonacciPolynomial_one]
    ring
  | more n ih₀ ih₁ =>
    have hL := generalizedFibonacciPolynomial_add_two
      (2 : ℤ[X]) (C (a : ℤ) * X) (C (a : ℤ) * X) (C (b : ℤ)) n
    rw [show m + (n + 1) = m + n + 1 by omega] at ih₁
    rw [show m + (n + 2) = m + n + 2 by omega,
      generalizedFibonacciPolynomial_add_two (0 : ℤ[X]) 1 _ _ (m + n),
      generalizedFibonacciPolynomial_add_two (0 : ℤ[X]) 1 _ _ n, hL]
    linear_combination C (a : ℤ) * X * ih₁ + C (b : ℤ) * ih₀

private lemma fibPoly_two_mul (a b r : ℕ) :
    𝔽[a, b] (2 * r) = 𝔽[a, b] r * 𝕃[a, b] r := by
  have h := two_mul_fibPoly_add a b r r
  rw [show r + r = 2 * r by omega] at h
  apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
  linear_combination h

private lemma fibPoly_odd_products (a b r : ℕ) :
    𝔽[a, b] (r + 1) * 𝕃[a, b] r = 𝔽[a, b] (2 * r + 1) + C ((-(b : ℤ)) ^ r) ∧
    𝔽[a, b] r * 𝕃[a, b] (r + 1) = 𝔽[a, b] (2 * r + 1) - C ((-(b : ℤ)) ^ r) := by
  have hadd := fibPoly_add_eq_mul_lucasPoly_sub a b (m := r + 1) (n := r) (by omega)
  have h2 := two_mul_fibPoly_add a b (r + 1) r
  rw [show r + 1 + r = 2 * r + 1 by omega] at hadd h2
  rw [show r + 1 - r = 1 by omega, generalizedFibonacciPolynomial_one, mul_one] at hadd
  constructor
  · linear_combination -hadd
  · linear_combination hadd - h2

private lemma fibPoly_two_mul_add_one_add (a b r : ℕ) :
    𝔽[a, b] (2 * r + 1) + C ((b : ℤ) ^ r) =
      if Even r then 𝔽[a, b] (r + 1) * 𝕃[a, b] r else 𝔽[a, b] r * 𝕃[a, b] (r + 1) := by
  obtain ⟨hadd, hsub⟩ := fibPoly_odd_products a b r
  split_ifs with hr
  · rw [hadd, hr.neg_pow]
  · rw [hsub, (Nat.not_even_iff_odd.mp hr).neg_pow, C_neg, sub_neg_eq_add]

private lemma fibPoly_two_mul_add_one_sub (a b r : ℕ) :
    𝔽[a, b] (2 * r + 1) - C ((b : ℤ) ^ r) =
      if Even r then 𝔽[a, b] r * 𝕃[a, b] (r + 1) else 𝔽[a, b] (r + 1) * 𝕃[a, b] r := by
  obtain ⟨hadd, hsub⟩ := fibPoly_odd_products a b r
  split_ifs with hr
  · rw [hsub, hr.neg_pow]
  · rw [hadd, (Nat.not_even_iff_odd.mp hr).neg_pow, C_neg, ← sub_eq_add_neg]

private lemma lucasPoly_odd_eq (a b r : ℕ) :
    𝕃[a, b] (2 * r + 1) =
      C (a : ℤ) * X * 𝔽[a, b] (2 * r + 1) + 2 * C (b : ℤ) * 𝔽[a, b] (2 * r) := by
  have h₁ := lucasPoly_eq a b (2 * r + 1)
  have h₂ := generalizedFibonacciPolynomial_add_two
    (0 : ℤ[X]) 1 (C (a : ℤ) * X) (C (b : ℤ)) (2 * r)
  linear_combination h₁ + 2 * h₂

private lemma lucasPoly_odd_add_eq (a b r : ℕ) :
    𝕃[a, b] (2 * r + 1) + C (a : ℤ) * X * 𝔽[a, b] (2 * r + 1) = 2 * 𝔽[a, b] (2 * r + 2) := by
  have h₁ := lucasPoly_eq a b (2 * r + 1)
  linear_combination h₁

private lemma fibPoly_dvd_odd {a b : ℕ} (hba : b ∣ a) (i : ℕ) :
    C ((-(b : ℤ)) ^ i) ∣ 𝔽[a, b] (2 * i + 1) := by
  have h := (fibPoly_even_odd_dvd hba i).2
  rcases Nat.even_or_odd i with hi | hi
  · rwa [hi.neg_pow]
  · rwa [hi.neg_pow, C_neg, neg_dvd]

private lemma fibPoly_dvd_fib_mul_lucas {a b : ℕ} (hba : b ∣ a) (i : ℕ) :
    C ((-(b : ℤ)) ^ i) ∣ 𝔽[a, b] (i + 1) * 𝕃[a, b] i := by
  rw [(fibPoly_odd_products a b i).1]
  exact dvd_add (fibPoly_dvd_odd hba i) dvd_rfl

private lemma fibPoly_dvd_lucas_mul_fib {a b : ℕ} (hba : b ∣ a) (i : ℕ) :
    C ((-(b : ℤ)) ^ i) ∣ 𝕃[a, b] (i + 1) * 𝔽[a, b] i := by
  rw [mul_comm, (fibPoly_odd_products a b i).2]
  exact dvd_sub (fibPoly_dvd_odd hba i) dvd_rfl

private noncomputable def polyForm (a b : ℕ) (u v : ℤ[X]) : ℤ[X] :=
  v ^ 2 - C (a : ℤ) * X * u * v - C (b : ℤ) * u ^ 2

private lemma polyForm_fib (a b i : ℕ) :
    polyForm a b (𝔽[a, b] i) (𝔽[a, b] (i + 1)) = C ((-(b : ℤ)) ^ i) := by
  unfold polyForm
  rw [← fibPoly_cassini, generalizedFibonacciPolynomial_add_two]
  ring

private lemma polyForm_advance {a b : ℕ} {c : ℤ} (hc : (a : ℤ) = b * c) (u v : ℤ[X]) :
    polyForm a b (u + C c * X * v) (v + C (a : ℤ) * X * (u + C c * X * v)) =
      polyForm a b u v := by
  unfold polyForm
  rw [hc, C_mul]
  ring

private lemma polyForm_ne_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {u v : ℤ[X]}
    (hv : v ≠ 0) : polyForm a b u v ≠ 0 := by
  by_cases hu : u = 0
  · simp [polyForm, hu, hv]
  intro h
  have hmap : (v.map (Int.castRingHom ℚ)) ^ 2 -
      C (a : ℚ) * X * (u.map (Int.castRingHom ℚ)) * (v.map (Int.castRingHom ℚ)) -
      C (b : ℚ) * (u.map (Int.castRingHom ℚ)) ^ 2 = 0 := by
    have h0 := congrArg (Polynomial.map (Int.castRingHom ℚ)) h
    rw [polyForm, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, Polynomial.map_zero,
      eq_intCast (Int.castRingHom ℚ), eq_intCast (Int.castRingHom ℚ),
      Int.cast_natCast, Int.cast_natCast] at h0
    exact h0
  let u' : ℚ[X] := u.map (Int.castRingHom ℚ)
  let v' : ℚ[X] := v.map (Int.castRingHom ℚ)
  have hu' : u' ≠ 0 := fun h0 =>
    hu (Polynomial.map_injective _ Int.cast_injective (h0.trans (Polynomial.map_zero _).symm))
  have hsq : (2 * v' - C (a : ℚ) * X * u') ^ 2 =
      (C ((a : ℚ) ^ 2) * X ^ 2 + C (4 * (b : ℚ))) * u' ^ 2 := by
    change v' ^ 2 - C (a : ℚ) * X * u' * v' - C (b : ℚ) * u' ^ 2 = 0 at hmap
    rw [C_pow, C_mul, map_ofNat]
    linear_combination 4 * hmap
  let P₁ : ℚ[X] := 2 * v' - C (a : ℚ) * X * u'
  let g := GCDMonoid.gcd P₁ u'
  have hg₀ : g ≠ 0 := gcd_ne_zero_of_right hu'
  let P₂ := P₁ / g
  let Q₂ := u' / g
  have hQ₂ : Q₂ ≠ 0 := right_div_gcd_ne_zero hu'
  have hcop : IsCoprime P₂ Q₂ := isCoprime_div_gcd_div_gcd hu'
  have hP₁ : P₁ = g * P₂ :=
    (EuclideanDomain.mul_div_cancel' hg₀ (GCDMonoid.gcd_dvd_left P₁ u')).symm
  have hQ₁ : u' = g * Q₂ :=
    (EuclideanDomain.mul_div_cancel' hg₀ (GCDMonoid.gcd_dvd_right P₁ u')).symm
  have hsq₂ : P₂ ^ 2 = (C ((a : ℚ) ^ 2) * X ^ 2 + C (4 * (b : ℚ))) * Q₂ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg₀)
    calc
      g ^ 2 * P₂ ^ 2 = P₁ ^ 2 := by rw [hP₁]; ring
      _ = (C ((a : ℚ) ^ 2) * X ^ 2 + C (4 * (b : ℚ))) * u' ^ 2 := hsq
      _ = g ^ 2 * ((C ((a : ℚ) ^ 2) * X ^ 2 + C (4 * (b : ℚ))) * Q₂ ^ 2) := by
        rw [hQ₁]; ring
  have hdvd : Q₂ ^ 2 ∣ P₂ ^ 2 := ⟨C ((a : ℚ) ^ 2) * X ^ 2 + C (4 * (b : ℚ)), by rw [hsq₂, mul_comm]⟩
  have hunit : IsUnit (Q₂ ^ 2) := by
    obtain ⟨s, t, hst⟩ := hcop.pow_left.pow_right
    refine isUnit_of_dvd_one ?_
    rw [← hst]
    exact dvd_add (dvd_mul_of_dvd_right hdvd s) (dvd_mul_left _ t)
  have hdegQ : Q₂.natDegree = 0 := by
    have h0 := natDegree_eq_zero_of_isUnit hunit
    rw [natDegree_pow] at h0
    omega
  let q₀ : ℚ := Q₂.coeff 0
  have hQ₂C : Q₂ = C q₀ := eq_C_of_natDegree_eq_zero hdegQ
  have hq₀ : q₀ ≠ 0 := by
    intro h0
    apply hQ₂
    rw [hQ₂C, h0, C_0]
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hrhs : P₂ ^ 2 = C (q₀ ^ 2 * (a : ℚ) ^ 2) * X ^ 2 + C (q₀ ^ 2 * 4 * (b : ℚ)) := by
    rw [hsq₂, hQ₂C]
    simp only [C_pow, C_mul, map_ofNat]
    ring
  have hdeg_rhs : (C (q₀ ^ 2 * (a : ℚ) ^ 2) * X ^ 2 + C (q₀ ^ 2 * 4 * (b : ℚ))).natDegree = 2 := by
    rw [natDegree_add_C, natDegree_C_mul_X_pow 2 _ (mul_ne_zero (pow_ne_zero 2 hq₀)
      (pow_ne_zero 2 ha'))]
  have hdegP : P₂.natDegree = 1 := by
    have h := congrArg natDegree hrhs
    rw [natDegree_pow, hdeg_rhs] at h
    omega
  have hP₂C : P₂ = C (P₂.coeff 1) * X + C (P₂.coeff 0) := by
    ext n
    rcases n with - | - | n
    · simp
    · simp
    · simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, add_zero,
        coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [hP₂C] at hrhs
  have hrhs' : C ((P₂.coeff 1) ^ 2) * X ^ 2 + C (2 * P₂.coeff 1 * P₂.coeff 0) * X +
      C ((P₂.coeff 0) ^ 2) = C (q₀ ^ 2 * (a : ℚ) ^ 2) * X ^ 2 + C (q₀ ^ 2 * 4 * (b : ℚ)) := by
    rw [← hrhs]
    simp only [C_pow, C_mul, map_ofNat]
    ring
  have hc2 : (P₂.coeff 1) ^ 2 = q₀ ^ 2 * (a : ℚ) ^ 2 := by
    have h := congrArg (fun p : ℚ[X] => p.coeff 2) hrhs'
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h
    linear_combination h
  have hc1 : 2 * P₂.coeff 1 * P₂.coeff 0 = 0 := by
    have h := congrArg (fun p : ℚ[X] => p.coeff 1) hrhs'
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h
    rcases h with h0 | h0 <;> simp [h0]
  have hc0 : (P₂.coeff 0) ^ 2 = q₀ ^ 2 * 4 * (b : ℚ) := by
    have h := congrArg (fun p : ℚ[X] => p.coeff 0) hrhs'
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h
    linear_combination h
  have hp₁ : P₂.coeff 1 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hc2
    exact mul_ne_zero (pow_ne_zero 2 hq₀) (pow_ne_zero 2 ha') hc2.symm
  have hp₀ : P₂.coeff 0 = 0 := by
    rcases mul_eq_zero.mp hc1 with h0 | h0
    · exact absurd ((mul_eq_zero.mp h0).resolve_left (by norm_num)) hp₁
    · exact h0
  rw [hp₀, zero_pow (by decide)] at hc0
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq₀) (by norm_num)) hb' hc0.symm

private lemma exists_int_poly_pair {q : RatFunc ℚ} (hq : q ≠ 0) :
    ∃ u v : ℤ[X], u ≠ 0 ∧ v ≠ 0 ∧ 0 < v.leadingCoeff ∧
      IsCoprime u.content v.content ∧
      IsCoprime (u.map (Int.castRingHom ℚ)) (v.map (Int.castRingHom ℚ)) ∧
      q = ι u / ι v := by
  let n := q.num
  let d := q.denom
  have hn : n ≠ 0 := RatFunc.num_ne_zero hq
  have hd : d ≠ 0 := RatFunc.denom_ne_zero q
  have hcop_nd : IsCoprime n d := RatFunc.isCoprime_num_denom q
  have hqnd : algebraMap ℚ[X] (RatFunc ℚ) n / algebraMap ℚ[X] (RatFunc ℚ) d = q :=
    RatFunc.num_div_denom q
  let u₀ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) n
  let v₀ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) d
  obtain ⟨c₁, hc₁, hspec₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) n
  obtain ⟨c₂, hc₂, hspec₂⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) d
  have hspec₁' : u₀.map (Int.castRingHom ℚ) = C (c₁ : ℚ) * n := by
    rw [algebraMap_int_eq] at hspec₁
    ext i
    have hi := congrArg (fun p : ℚ[X] => p.coeff i) hspec₁
    rw [AddMonoidAlgebra.coeff_smul_apply, zsmul_eq_mul] at hi
    rw [hi, coeff_C_mul]
  have hspec₂' : v₀.map (Int.castRingHom ℚ) = C (c₂ : ℚ) * d := by
    rw [algebraMap_int_eq] at hspec₂
    ext i
    have hi := congrArg (fun p : ℚ[X] => p.coeff i) hspec₂
    rw [AddMonoidAlgebra.coeff_smul_apply, zsmul_eq_mul] at hi
    rw [hi, coeff_C_mul]
  have hc₁' : c₁ ≠ 0 := nonZeroDivisors.ne_zero hc₁
  have hc₂' : c₂ ≠ 0 := nonZeroDivisors.ne_zero hc₂
  let c : ℤ := c₁ * c₂
  have hc' : c ≠ 0 := mul_ne_zero hc₁' hc₂'
  let u₁ : ℤ[X] := C c₂ * u₀
  let v₁ : ℤ[X] := C c₁ * v₀
  have hu₁_map : u₁.map (Int.castRingHom ℚ) = C (c : ℚ) * n := by
    dsimp [u₁, c]
    rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, hspec₁', Int.cast_mul, C_mul]
    ring
  have hv₁_map : v₁.map (Int.castRingHom ℚ) = C (c : ℚ) * d := by
    dsimp [v₁, c]
    rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, hspec₂', Int.cast_mul, C_mul]
    ring
  have hu₁ : u₁ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hu₁_map
    exact mul_ne_zero (C_ne_zero.mpr (Int.cast_ne_zero.mpr hc')) hn hu₁_map.symm
  have hv₁ : v₁ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hv₁_map
    exact mul_ne_zero (C_ne_zero.mpr (Int.cast_ne_zero.mpr hc')) hd hv₁_map.symm
  let g : ℤ := Int.gcd u₁.content v₁.content
  have hg_pos : 0 < g := by
    have hv₁c : v₁.content ≠ 0 := mt content_eq_zero_iff.mp hv₁
    have hg0 : Int.gcd u₁.content v₁.content ≠ 0 := by
      intro h0
      rw [Int.gcd_eq_zero_iff] at h0
      exact hv₁c h0.2
    exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hg0)
  obtain ⟨u₂, hu₂⟩ := dvd_content_iff_C_dvd.mp (Int.gcd_dvd_left u₁.content v₁.content)
  obtain ⟨v₂, hv₂⟩ := dvd_content_iff_C_dvd.mp (Int.gcd_dvd_right u₁.content v₁.content)
  have hu₂_ne : u₂ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hu₂
    exact hu₁ hu₂
  have hv₂_ne : v₂ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hv₂
    exact hv₁ hv₂
  have hcop₂ : IsCoprime u₂.content v₂.content := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    let k := Int.gcd u₂.content v₂.content
    have hku : (g * k : ℤ) ∣ u₁.content := by
      rw [dvd_content_iff_C_dvd, C_mul, hu₂]
      exact mul_dvd_mul_left (C g) (dvd_content_iff_C_dvd.mp (Int.gcd_dvd_left _ _))
    have hkv : (g * k : ℤ) ∣ v₁.content := by
      rw [dvd_content_iff_C_dvd, C_mul, hv₂]
      exact mul_dvd_mul_left (C g) (dvd_content_iff_C_dvd.mp (Int.gcd_dvd_right _ _))
    have hgk : (g * k : ℤ) ∣ g := Int.dvd_coe_gcd hku hkv
    obtain ⟨m, hm⟩ := hgk
    have hkm : 1 = (k : ℤ) * m := mul_left_cancel₀ hg_pos.ne' (by linear_combination hm)
    have hk1 : k ∣ 1 := by
      simpa using Int.natAbs_dvd_natAbs.mpr ⟨m, hkm⟩
    exact Nat.dvd_one.mp hk1
  have mk_pair : ∀ (s : ℤ) (hs : s ≠ 0) (u v : ℤ[X]),
      u.map (Int.castRingHom ℚ) = C ((s : ℚ) / g) * n →
      v.map (Int.castRingHom ℚ) = C ((s : ℚ) / g) * d →
      IsCoprime u.content v.content → 0 < v.leadingCoeff → u ≠ 0 → v ≠ 0 →
      ∃ u' v' : ℤ[X], u' ≠ 0 ∧ v' ≠ 0 ∧ 0 < v'.leadingCoeff ∧
        IsCoprime u'.content v'.content ∧
        IsCoprime (u'.map (Int.castRingHom ℚ)) (v'.map (Int.castRingHom ℚ)) ∧
        q = ι u' / ι v' := by
    intro s hs u v hum hvm hcopv hvpos hu0 hv0
    refine ⟨u, v, hu0, hv0, hvpos, hcopv, ?_, ?_⟩
    · let α : ℚ := (s : ℚ) / g
      have hα : α ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hs) (Int.cast_ne_zero.mpr hg_pos.ne')
      obtain ⟨x, y, hxy⟩ := hcop_nd
      refine ⟨C α⁻¹ * x, C α⁻¹ * y, ?_⟩
      rw [hum, hvm]
      calc
        C α⁻¹ * x * (C α * n) + C α⁻¹ * y * (C α * d)
            = (C α⁻¹ * C α) * (x * n + y * d) := by ring
        _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hα, C_1, hxy, mul_one]
    · rw [← hqnd, hum, hvm]
      let α : ℚ := (s : ℚ) / g
      have hα : α ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hs) (Int.cast_ne_zero.mpr hg_pos.ne')
      have hCα : algebraMap ℚ[X] (RatFunc ℚ) (C α) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (C_ne_zero.mpr hα)
      rw [map_mul, map_mul, mul_div_mul_left _ _ hCα]
  have hCg : C (g : ℚ) = (C g).map (Int.castRingHom ℚ) := by rw [Polynomial.map_C, eq_intCast]
  have hu₂_map : u₂.map (Int.castRingHom ℚ) = C ((c : ℚ) / g) * n := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (Int.cast_ne_zero.mpr hg_pos.ne'))
    conv_lhs => rw [hCg, ← Polynomial.map_mul, ← hu₂]
    rw [hu₁_map, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hg_pos.ne')]
  have hv₂_map : v₂.map (Int.castRingHom ℚ) = C ((c : ℚ) / g) * d := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (Int.cast_ne_zero.mpr hg_pos.ne'))
    conv_lhs => rw [hCg, ← Polynomial.map_mul, ← hv₂]
    rw [hv₁_map, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hg_pos.ne')]
  rcases lt_trichotomy v₂.leadingCoeff 0 with hv₂_neg | hv₂_zero | hv₂_pos
  · have hcu : Associated (-u₂).content u₂.content := by
      have h := associated_content_C_mul (-1 : ℤ) u₂
      rw [C_neg, C_1, neg_mul, one_mul] at h
      exact h.trans ⟨(-1 : ℤˣ), by simp⟩
    have hcv : Associated (-v₂).content v₂.content := by
      have h := associated_content_C_mul (-1 : ℤ) v₂
      rw [C_neg, C_1, neg_mul, one_mul] at h
      exact h.trans ⟨(-1 : ℤˣ), by simp⟩
    have hcop_neg : IsCoprime (-u₂).content (-v₂).content := by
      obtain ⟨x, y, hxy⟩ := hcop₂
      obtain ⟨k₁, hk₁⟩ := hcu.dvd
      obtain ⟨k₂, hk₂⟩ := hcv.dvd
      rw [hk₁, hk₂] at hxy
      exact ⟨x * k₁, y * k₂, by linear_combination hxy⟩
    refine mk_pair (-c) (neg_ne_zero.mpr hc') (-u₂) (-v₂) ?_ ?_ hcop_neg
      (by simpa [leadingCoeff_neg] using hv₂_neg) (neg_ne_zero.mpr hu₂_ne)
      (neg_ne_zero.mpr hv₂_ne)
    · rw [Polynomial.map_neg, hu₂_map, Int.cast_neg, neg_div, C_neg, neg_mul]
    · rw [Polynomial.map_neg, hv₂_map, Int.cast_neg, neg_div, C_neg, neg_mul]
  · exact absurd (leadingCoeff_eq_zero.mp hv₂_zero) hv₂_ne
  · exact mk_pair c hc' u₂ v₂ hu₂_map hv₂_map hcop₂ hv₂_pos hu₂_ne hv₂_ne

private def polyMatches (a b : ℕ) (u v : ℤ[X]) (n : ℕ) : Prop :=
  u * 𝔽[a, b] (n + 1) = v * 𝔽[a, b] n

private lemma polyMatches_advance {a b n : ℕ} {c : ℤ} (hc : (a : ℤ) = b * c)
    {u v : ℤ[X]} (h : polyMatches a b u v n) :
    polyMatches a b (u + C c * X * v) (v + C (a : ℤ) * X * (u + C c * X * v)) (n + 2) := by
  unfold polyMatches at h ⊢
  rw [show n + 2 + 1 = (n + 1) + 2 by rfl,
    generalizedFibonacciPolynomial_add_two (0 : ℤ[X]) 1 _ _ (n + 1),
    generalizedFibonacciPolynomial_add_two (0 : ℤ[X]) 1 _ _ n]
  rw [hc, C_mul] at h ⊢
  linear_combination C (b : ℤ) * h

private lemma poly_descent {a b : ℕ} {c k : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : (a : ℤ) = b * c) (u v : ℤ[X]) (hu : 0 ≤ u.leadingCoeff)
    (hv : 0 < v.leadingCoeff) (hf : polyForm a b u v = C k)
    (hkv : C k ∣ v) (hka : k ∣ a) :
    ∃ n : ℕ, polyMatches a b u v n := by
  by_cases hu₀ : u = 0
  · exact ⟨0, by simp [polyMatches, hu₀]⟩
  have hu_pos : 0 < u.leadingCoeff := lt_of_le_of_ne hu (leadingCoeff_ne_zero.mpr hu₀).symm
  have hv₀ : v ≠ 0 := leadingCoeff_ne_zero.mp hv.ne'
  have ha' : (a : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ha.ne'
  have hb' : (b : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hb.ne'
  have hAdeg : (C (a : ℤ) * X).natDegree = 1 := natDegree_C_mul_X _ ha'
  have hAne : C (a : ℤ) * X ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [hAdeg]; decide)
  have hT₁deg : (C (a : ℤ) * X * u * v).natDegree = 1 + u.natDegree + v.natDegree := by
    rw [natDegree_mul (mul_ne_zero hAne hu₀) hv₀, natDegree_mul hAne hu₀, hAdeg]
  have hvdeg : v.natDegree = u.natDegree + 1 := by
    have hsum : v ^ 2 = C (a : ℤ) * X * u * v + (C (b : ℤ) * u ^ 2 + C k) := by
      unfold polyForm at hf
      linear_combination hf
    have hdeg := congrArg natDegree hsum
    rw [natDegree_pow] at hdeg
    have hT₂le : (C (b : ℤ) * u ^ 2 + C k).natDegree ≤ 2 * u.natDegree := by
      rw [natDegree_add_C, natDegree_C_mul hb', natDegree_pow]
    by_contra hne
    rcases lt_trichotomy v.natDegree (u.natDegree + 1) with hlt | hne' | hgt
    · by_cases hveq : v.natDegree = u.natDegree
      · have hlt2 : (C (b : ℤ) * u ^ 2 + C k).natDegree <
            (C (a : ℤ) * X * u * v).natDegree := by omega
        rw [natDegree_add_eq_left_of_natDegree_lt hlt2, hT₁deg] at hdeg
        omega
      · have hT₂eq : (C (b : ℤ) * u ^ 2 + C k).natDegree = 2 * u.natDegree := by
          rw [natDegree_add_C, natDegree_C_mul hb', natDegree_pow]
        by_cases hlt1 : (C (a : ℤ) * X * u * v).natDegree <
            (C (b : ℤ) * u ^ 2 + C k).natDegree
        · rw [natDegree_add_eq_right_of_natDegree_lt hlt1, hT₂eq] at hdeg
          omega
        · have hTeq : 1 + u.natDegree + v.natDegree = 2 * u.natDegree := by omega
          have hu1 : 1 ≤ u.natDegree := by omega
          have hc := congrArg (fun p : ℤ[X] => p.coeff (2 * u.natDegree)) hsum
          have hv2lt : (v ^ 2).natDegree < 2 * u.natDegree := by
            rw [natDegree_pow]; omega
          rw [coeff_eq_zero_of_natDegree_lt hv2lt, coeff_add] at hc
          have hc1' : (C (a : ℤ) * X * u * v).coeff (2 * u.natDegree) =
              (a : ℤ) * u.leadingCoeff * v.leadingCoeff := by
            rw [← hTeq, ← hT₁deg, coeff_natDegree, leadingCoeff_mul, leadingCoeff_mul,
              leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
          have hltdeg : (C k).degree < (C (b : ℤ) * u ^ 2).degree := by
            apply degree_lt_degree
            rw [natDegree_C, natDegree_C_mul hb', natDegree_pow]
            omega
          have hc2' : (C (b : ℤ) * u ^ 2 + C k).coeff (2 * u.natDegree) =
              (b : ℤ) * u.leadingCoeff ^ 2 := by
            rw [← hT₂eq, coeff_natDegree, leadingCoeff_add_of_degree_lt' hltdeg,
              leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow]
          rw [hc1', hc2'] at hc
          have ha0 : (0 : ℤ) < a := Int.natCast_pos.mpr ha
          have hb0 : (0 : ℤ) < b := Int.natCast_pos.mpr hb
          have hpos1 : 0 < (a : ℤ) * u.leadingCoeff * v.leadingCoeff :=
            mul_pos (mul_pos ha0 hu_pos) hv
          have hpos2 : 0 < (b : ℤ) * u.leadingCoeff ^ 2 := mul_pos hb0 (sq_pos_of_pos hu_pos)
          linarith only [hc, hpos1, hpos2]
    · exact hne hne'
    · have hle := natDegree_add_le (C (a : ℤ) * X * u * v) (C (b : ℤ) * u ^ 2 + C k)
      rw [← hdeg, hT₁deg] at hle
      omega
  let s := v - C (a : ℤ) * X * u
  have hvs : v * s = C (b : ℤ) * u ^ 2 + C k := by
    dsimp only [s]
    unfold polyForm at hf
    linear_combination hf
  by_cases hs₀ : s = 0
  · refine ⟨1, ?_⟩
    unfold polyMatches
    change u * 𝔽[a, b] (0 + 2) = v * 𝔽[a, b] 1
    have hsv : v = C (a : ℤ) * X * u := sub_eq_zero.mp hs₀
    simp only [generalizedFibonacciPolynomial_add_two, Nat.zero_add,
      generalizedFibonacciPolynomial_zero, generalizedFibonacciPolynomial_one]
    rw [hsv]
    ring
  have hudeg : 1 ≤ u.natDegree := by
    by_contra! h0
    have hu0' : u.natDegree = 0 := by omega
    have hdeg := congrArg natDegree hvs
    rw [natDegree_mul hv₀ hs₀, natDegree_add_C, natDegree_C_mul hb', natDegree_pow,
      hu0', hvdeg] at hdeg
    omega
  have hsdeg : s.natDegree = u.natDegree - 1 := by
    have hdeg := congrArg natDegree hvs
    rw [natDegree_mul hv₀ hs₀, natDegree_add_C, natDegree_C_mul hb', natDegree_pow, hvdeg] at hdeg
    omega
  have hs_pos : 0 < s.leadingCoeff := by
    have hlt : (C k).degree < (C (b : ℤ) * u ^ 2).degree := by
      apply degree_lt_degree
      rw [natDegree_C, natDegree_C_mul hb', natDegree_pow]
      omega
    have hlead := congrArg leadingCoeff hvs
    rw [leadingCoeff_mul, leadingCoeff_add_of_degree_lt' hlt, leadingCoeff_mul,
      leadingCoeff_C, leadingCoeff_pow] at hlead
    have hpos : 0 < (b : ℤ) * u.leadingCoeff ^ 2 := by positivity
    have hpos' : 0 < v.leadingCoeff * s.leadingCoeff := by rw [hlead]; exact hpos
    exact pos_of_mul_pos_right hpos' hv.le
  let t := u - C c * X * s
  have hds : C k ∣ s := by
    have hka' : C k ∣ C (a : ℤ) := map_dvd C hka
    dsimp only [s]
    exact dvd_sub hkv ((hka'.mul_right X).mul_right u)
  have hst : C (b : ℤ) * u * t = s ^ 2 - C k := by
    dsimp only [t, s] at hvs ⊢
    rw [show C (a : ℤ) = C (b : ℤ) * C c by rw [hc, C_mul]] at hvs ⊢
    linear_combination -hvs
  by_cases ht₀ : t = 0
  · refine ⟨2, ?_⟩
    unfold polyMatches
    change u * 𝔽[a, b] (1 + 2) = v * 𝔽[a, b] (0 + 2)
    have htu : u = C c * X * s := sub_eq_zero.mp ht₀
    have htv : v = s + C (a : ℤ) * X * u := by dsimp [s]; ring
    simp only [generalizedFibonacciPolynomial_add_two, Nat.zero_add,
      generalizedFibonacciPolynomial_zero, generalizedFibonacciPolynomial_one]
    rw [htv, htu, hc, C_mul]
    ring
  have hsdeg1 : 1 ≤ s.natDegree := by
    by_contra! h0
    have hs0' : s.natDegree = 0 := by omega
    have hdeg := congrArg natDegree hst
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hb') hu₀) ht₀,
      natDegree_mul (C_ne_zero.mpr hb') hu₀, natDegree_C, zero_add,
      natDegree_sub_C, natDegree_pow, hs0'] at hdeg
    omega
  have htdeg : t.natDegree < u.natDegree := by
    have hdeg := congrArg natDegree hst
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hb') hu₀) ht₀,
      natDegree_mul (C_ne_zero.mpr hb') hu₀, natDegree_C, zero_add,
      natDegree_sub_C, natDegree_pow, hsdeg] at hdeg
    omega
  have ht_pos : 0 < t.leadingCoeff := by
    have hlt : (C k).degree < (s ^ 2).degree := by
      apply degree_lt_degree
      rw [natDegree_C, natDegree_pow]
      omega
    have hlead := congrArg leadingCoeff hst
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_sub_of_degree_lt hlt, leadingCoeff_pow] at hlead
    have hpos : 0 < s.leadingCoeff ^ 2 := sq_pos_of_pos hs_pos
    have hbu : 0 < (b : ℤ) * u.leadingCoeff := by positivity
    have hpos' : 0 < (b : ℤ) * u.leadingCoeff * t.leadingCoeff := by rw [hlead]; exact hpos
    exact pos_of_mul_pos_right hpos' hbu.le
  have htu : t + C c * X * s = u := sub_add_cancel ..
  have hsv : s + C (a : ℤ) * X * u = v := sub_add_cancel ..
  have hfts : polyForm a b t s = C k := by
    have he := polyForm_advance hc t s
    rw [htu, hsv] at he
    exact he.symm.trans hf
  obtain ⟨n, hn⟩ := poly_descent ha hb hc t s ht_pos.le hs_pos hfts hds hka
  exact ⟨n + 2, by simpa only [htu, hsv] using polyMatches_advance hc hn⟩
termination_by u.natDegree
decreasing_by omega

private lemma polyGenFun_denom_ne_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (q : RatFunc ℚ) :
    1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2 ≠ 0 := by
  by_cases hq : q = 0
  · simp [hq]
  obtain ⟨u, v, _, hv₀, _, _, _, rfl⟩ := exists_int_poly_pair hq
  have hv' : (ι v : RatFunc ℚ) ≠ 0 := iota_ne_zero hv₀
  have hform : (ι (polyForm a b u v) : RatFunc ℚ) ≠ 0 :=
    iota_ne_zero (polyForm_ne_zero ha hb hv₀)
  have heq : 1 - (a : RatFunc ℚ) * RatFunc.X * (ι u / ι v) - (b : RatFunc ℚ) * (ι u / ι v) ^ 2 =
      ι (polyForm a b u v) / (ι v) ^ 2 := by
    unfold polyForm
    simp only [iota_sub, iota_pow, iota_mul, iota_C_nat, iota_X]
    field_simp [hv']
  rw [heq]
  exact div_ne_zero hform (pow_ne_zero 2 hv')

private lemma fibPolyGenFun_reflect {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {q : RatFunc ℚ}
    (hq : q ≠ 0) :
    (-1 / ((b : RatFunc ℚ) * q)) /
        (1 - (a : RatFunc ℚ) * RatFunc.X * (-1 / ((b : RatFunc ℚ) * q)) -
          (b : RatFunc ℚ) * (-1 / ((b : RatFunc ℚ) * q)) ^ 2) =
      q / (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) := by
  have hb' : (b : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hD := polyGenFun_denom_ne_zero ha hb q
  have hD' := polyGenFun_denom_ne_zero ha hb (-1 / ((b : RatFunc ℚ) * q))
  have hbq : (b : RatFunc ℚ) * q ≠ 0 := mul_ne_zero hb' hq
  rw [div_eq_div_iff hD' hD]
  field_simp [hb', hq, hbq]
  ring

private lemma lucasPolyGenFun_reflect {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {q : RatFunc ℚ}
    (hq : q ≠ 0) :
    (2 - (a : RatFunc ℚ) * RatFunc.X * (-1 / ((b : RatFunc ℚ) * q))) /
        (1 - (a : RatFunc ℚ) * RatFunc.X * (-1 / ((b : RatFunc ℚ) * q)) -
          (b : RatFunc ℚ) * (-1 / ((b : RatFunc ℚ) * q)) ^ 2) =
      2 - (2 - (a : RatFunc ℚ) * RatFunc.X * q) /
        (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) := by
  have hb' : (b : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hD := polyGenFun_denom_ne_zero ha hb q
  have hD' := polyGenFun_denom_ne_zero ha hb (-1 / ((b : RatFunc ℚ) * q))
  have hbq : (b : RatFunc ℚ) * q ≠ 0 := mul_ne_zero hb' hq
  have hsub : 2 - (2 - (a : RatFunc ℚ) * RatFunc.X * q) /
        (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) =
      (2 * (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) -
        (2 - (a : RatFunc ℚ) * RatFunc.X * q)) /
        (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) := by
    rw [eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
  rw [hsub, div_eq_div_iff hD' hD]
  field_simp [hb', hq, hbq]
  ring

private lemma fibPolyGenFun_of_pos_leading {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ∣ a)
    {u v : ℤ[X]} (hv0 : v ≠ 0) (hu_pos : 0 < u.leadingCoeff)
    (hv_pos : 0 < v.leadingCoeff) (hcop_c : IsCoprime u.content v.content)
    (hcop_q : IsCoprime (u.map (Int.castRingHom ℚ)) (v.map (Int.castRingHom ℚ)))
    {P : ℤ[X]}
    (hP : (ι u / ι v) /
        (1 - (a : RatFunc ℚ) * RatFunc.X * (ι u / ι v) - (b : RatFunc ℚ) * (ι u / ι v) ^ 2) =
      ι P) :
    ∃ i : ℕ, ι u / ι v = ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1)) := by
  have hv' : (ι v : RatFunc ℚ) ≠ 0 := iota_ne_zero hv0
  have hform_ne : polyForm a b u v ≠ 0 := polyForm_ne_zero ha hb hv0
  have heq : (ι u / ι v) /
      (1 - (a : RatFunc ℚ) * RatFunc.X * (ι u / ι v) - (b : RatFunc ℚ) * (ι u / ι v) ^ 2) =
      ι (u * v) / ι (polyForm a b u v) := by
    unfold polyForm
    simp only [iota_sub, iota_pow, iota_mul, iota_C_nat, iota_X]
    field_simp [hv']
  rw [heq, div_eq_iff (iota_ne_zero hform_ne), ← iota_mul] at hP
  have huv : u * v = P * polyForm a b u v := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    exact RatFunc.algebraMap_injective ℚ hP
  let H := polyForm a b u v
  change u * v = P * H at huv
  let u' := u.map (Int.castRingHom ℚ)
  let v' := v.map (Int.castRingHom ℚ)
  let H' := H.map (Int.castRingHom ℚ)
  have hH'dvd : H' ∣ u' * v' := by
    refine ⟨P.map (Int.castRingHom ℚ), ?_⟩
    have hm := congrArg (Polynomial.map (Int.castRingHom ℚ)) huv
    rw [Polynomial.map_mul, Polynomial.map_mul] at hm
    exact hm.trans (mul_comm _ _)
  have hH'def : H' = v' ^ 2 - C (a : ℚ) * X * u' * v' - C (b : ℚ) * u' ^ 2 := by
    dsimp only [H', H, u', v']
    rw [polyForm, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_C, Polynomial.map_X,
      eq_intCast (Int.castRingHom ℚ), eq_intCast (Int.castRingHom ℚ),
      Int.cast_natCast, Int.cast_natCast]
  have hcop_H'u' : IsCoprime H' u' := by
    rw [show H' = v' ^ 2 - u' * (C (a : ℚ) * X * v' + C (b : ℚ) * u') by rw [hH'def]; ring,
      IsCoprime.sub_mul_left_left_iff]
    exact hcop_q.symm.pow_left
  have hH'v' : H' ∣ v' := hcop_H'u'.dvd_of_dvd_mul_left hH'dvd
  have hH'bu' : H' ∣ C (b : ℚ) * u' ^ 2 := by
    rw [show C (b : ℚ) * u' ^ 2 = v' * (v' - C (a : ℚ) * X * u') - H' by rw [hH'def]; ring]
    exact dvd_sub (hH'v'.mul_right _) dvd_rfl
  have hH'b : H' ∣ C (b : ℚ) := (hcop_H'u'.pow_right (n := 2)).dvd_of_dvd_mul_right hH'bu'
  have hb' : (C (b : ℚ) : ℚ[X]) ≠ 0 := C_ne_zero.mpr (Nat.cast_ne_zero.mpr hb.ne')
  have hHdeg : H.natDegree = 0 := by
    have hle := natDegree_le_of_dvd hH'b hb'
    rw [natDegree_C, natDegree_map_eq_of_injective Int.cast_injective H] at hle
    omega
  let k : ℤ := H.coeff 0
  have hHC : H = C k := eq_C_of_natDegree_eq_zero hHdeg
  have hk_ne : k ≠ 0 := by
    intro h0
    apply hform_ne
    change H = 0
    rw [hHC, h0, C_0]
  have hcop_ku : IsCoprime k u.content := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp_gcd : (p : ℤ) ∣ (Int.gcd k u.content : ℤ) := Int.natCast_dvd.mpr hpd
    have hpk : (p : ℤ) ∣ k := hp_gcd.trans (Int.gcd_dvd_left k u.content)
    have hpu : (p : ℤ) ∣ u.content := hp_gcd.trans (Int.gcd_dvd_right k u.content)
    have hpH : C (p : ℤ) ∣ H := by
      rw [hHC]
      exact map_dvd C hpk
    have hp_u : C (p : ℤ) ∣ u := dvd_content_iff_C_dvd.mp hpu
    have hp_v2 : C (p : ℤ) ∣ v ^ 2 := by
      rw [show v ^ 2 = H + C (a : ℤ) * X * u * v + C (b : ℤ) * u ^ 2 by
        dsimp [H]; unfold polyForm; ring]
      exact dvd_add (dvd_add hpH ((hp_u.mul_left _).mul_right _))
        ((hp_u.trans (dvd_pow_self u (by decide))).mul_left _)
    have hp_vc2 : (p : ℤ) ∣ v.content ^ 2 := by
      have hc := dvd_content_iff_C_dvd.mpr hp_v2
      rwa [pow_two, content_mul, ← pow_two] at hc
    have hp_vc : (p : ℤ) ∣ v.content := by
      apply Int.natCast_dvd.mpr
      exact hp.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hp_vc2)
    have hpg : p ∣ Int.gcd u.content v.content := Int.natCast_dvd.mp (Int.dvd_coe_gcd hpu hp_vc)
    rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_c] at hpg
    exact hp.ne_one (Nat.dvd_one.mp hpg)
  have hkv : C k ∣ v := by
    rw [dvd_content_iff_C_dvd.symm]
    have hkuv : k ∣ u.content * v.content := by
      have hc : (C k).content ∣ (u * v).content := by
        rw [← hHC, huv, content_mul]
        exact dvd_mul_left _ _
      rw [content_mul, content_C] at hc
      exact (normalize_associated k).symm.dvd.trans hc
    exact hcop_ku.dvd_of_dvd_mul_left hkuv
  have hkb : k ∣ (b : ℤ) := by
    have hCkb : C k ∣ C (b : ℤ) * u ^ 2 := by
      rw [show C (b : ℤ) * u ^ 2 = v * (v - C (a : ℤ) * X * u) - H by
        dsimp [H]; unfold polyForm; ring, hHC]
      exact dvd_sub (hkv.mul_right _) dvd_rfl
    have hkb' : k ∣ (b : ℤ) * u.content ^ 2 := by
      obtain ⟨w, hw⟩ := hCkb
      have hc : (C k).content ∣ (C (b : ℤ) * u ^ 2).content := by
        rw [hw, content_mul]
        exact dvd_mul_right _ _
      rw [content_C, content_C_mul, pow_two, content_mul, ← pow_two] at hc
      exact (normalize_associated k).symm.dvd.trans
        (hc.trans (mul_dvd_mul_right (normalize_associated (b : ℤ)).dvd _))
    exact (hcop_ku.pow_right (n := 2)).dvd_of_dvd_mul_right hkb'
  obtain ⟨c, hc⟩ := hba
  have hc' : (a : ℤ) = b * c := by exact_mod_cast hc
  have hka : k ∣ (a : ℤ) := hkb.trans ⟨c, hc'⟩
  obtain ⟨i, hi⟩ := poly_descent ha hb hc' u v hu_pos.le hv_pos hHC hkv hka
  refine ⟨i, ?_⟩
  rw [div_eq_div_iff hv' (iota_ne_zero (fib_ne_zero ha i)), ← iota_mul, ← iota_mul]
  apply congrArg (algebraMap ℚ[X] (RatFunc ℚ) ∘ Polynomial.map (Int.castRingHom ℚ))
  unfold polyMatches at hi
  exact hi.trans (mul_comm _ _)

private lemma fibPolyGenFun_mem_forward {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ∣ a)
    {q : RatFunc ℚ}
    (h : ∃ P : ℤ[X], q / (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) = ι P) :
    (∃ i : ℕ, q = ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) ∨
      ∃ i : ℕ, 0 < i ∧ q = -ι (𝔽[a, b] (i + 1)) / ((b : RatFunc ℚ) * ι (𝔽[a, b] i)) := by
  by_cases hq : q = 0
  · exact Or.inl ⟨0, by simp [hq]⟩
  obtain ⟨P, hP⟩ := h
  obtain ⟨u, v, hu0, hv0, hv_pos, hcop_c, hcop_q, rfl⟩ := exists_int_poly_pair hq
  rcases lt_trichotomy u.leadingCoeff 0 with hu_neg | hu_zero | hu_pos
  · let q' := -1 / ((b : RatFunc ℚ) * (ι u / ι v))
    have hq' : q' ≠ 0 := by
      apply div_ne_zero (by norm_num)
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hb.ne') hq
    have hP' : q' / (1 - (a : RatFunc ℚ) * RatFunc.X * q' - (b : RatFunc ℚ) * q' ^ 2) = ι P := by
      rw [fibPolyGenFun_reflect ha hb hq]
      exact hP
    obtain ⟨u', v', hu'0, hv'0, hv'_pos, hcop'_c, hcop'_q, hq'eq⟩ := exists_int_poly_pair hq'
    have hu'_pos : 0 < u'.leadingCoeff := by
      have hb' : (b : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      have hbu_ne : -C (b : ℤ) * u ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (Int.natCast_ne_zero.mpr hb.ne'))) hu0
      have hrel : (ι u' : RatFunc ℚ) / ι v' = ι v / ι (-C (b : ℤ) * u) := by
        rw [← hq'eq]
        dsimp [q']
        rw [iota_mul, iota_neg, iota_C_nat]
        field_simp [hb', iota_ne_zero hu0, iota_ne_zero hv0]
      have hcross : u'.map (Int.castRingHom ℚ) * ((-C (b : ℤ) * u).map (Int.castRingHom ℚ)) =
          v'.map (Int.castRingHom ℚ) * v.map (Int.castRingHom ℚ) := by
        apply RatFunc.algebraMap_injective ℚ
        rw [map_mul, map_mul]
        have h' := (div_eq_div_iff (iota_ne_zero hv'0) (iota_ne_zero hbu_ne)).mp hrel
        linear_combination h'
      have hlead := congrArg leadingCoeff hcross
      rw [leadingCoeff_mul, leadingCoeff_mul,
        leadingCoeff_map_of_injective Int.cast_injective,
        leadingCoeff_map_of_injective Int.cast_injective,
        leadingCoeff_map_of_injective Int.cast_injective,
        leadingCoeff_map_of_injective Int.cast_injective] at hlead
      have hlead' : u'.leadingCoeff * (-C (b : ℤ) * u).leadingCoeff =
          v'.leadingCoeff * v.leadingCoeff := by
        apply (Int.cast_injective (α := ℚ))
        push_cast
        simpa only [eq_intCast] using hlead
      have hbu_pos : 0 < (-C (b : ℤ) * u).leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_neg, leadingCoeff_C]
        have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
        nlinarith only [hb0, hu_neg]
      have hu'_pos : 0 < u'.leadingCoeff := by
        have hpos' : 0 < u'.leadingCoeff * (-C (b : ℤ) * u).leadingCoeff := by
          rw [hlead']
          exact mul_pos hv'_pos hv_pos
        exact pos_of_mul_pos_left hpos' hbu_pos.le
      exact hu'_pos
    rw [hq'eq] at hP'
    obtain ⟨i, hi⟩ := fibPolyGenFun_of_pos_leading ha hb hba hv'0 hu'_pos hv'_pos
      hcop'_c hcop'_q hP'
    have hi0 : i ≠ 0 := by
      rintro rfl
      rw [generalizedFibonacciPolynomial_zero, iota_zero, zero_div] at hi
      exact hq' (hq'eq.trans hi)
    refine Or.inr ⟨i, Nat.pos_of_ne_zero hi0, ?_⟩
    have hb' : (b : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hFi : (ι (𝔽[a, b] i) : RatFunc ℚ) ≠ 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      exact iota_ne_zero (fib_ne_zero ha j)
    have hFi1 : (ι (𝔽[a, b] (i + 1)) : RatFunc ℚ) ≠ 0 := iota_ne_zero (fib_ne_zero ha i)
    have hqq' : (ι u / ι v) = -1 / ((b : RatFunc ℚ) * q') := by
      dsimp [q']
      field_simp [hb', hq]
    rw [hqq', hq'eq, hi]
    field_simp [hb', hFi, hFi1]
  · exact absurd (leadingCoeff_eq_zero.mp hu_zero) hu0
  · exact Or.inl (fibPolyGenFun_of_pos_leading ha hb hba hv0 hu_pos hv_pos hcop_c hcop_q hP)

private lemma evalGenFun_denom_ne_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ∣ a)
    (q : ℚ) : 1 - (a : ℚ) * q - b * q ^ 2 ≠ 0 := by
  intro h
  by_cases hq0 : q = 0
  · simp [hq0] at h
  let p := q.num
  let r : ℤ := q.den
  have hr : 0 < r := Int.natCast_pos.mpr q.den_pos
  have hqr : (p : ℚ) / r = q := by simpa [p, r] using q.num_div_den
  rw [← hqr] at h
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hz : r ^ 2 - (a : ℤ) * p * r - b * p ^ 2 = 0 := by
    apply (Int.cast_injective (α := ℚ))
    push_cast
    field_simp [hrq] at h
    linear_combination h
  have hp : p ≠ 0 := by
    intro hp0
    rw [hp0] at hz
    nlinarith only [hz, hr]
  have hsq : (2 * r - a * p) ^ 2 = (a ^ 2 + 4 * b) * p ^ 2 := by linear_combination 4 * hz
  let x := (2 * r - a * p).natAbs
  let y := p.natAbs
  have hy : 0 < y := Int.natAbs_pos.mpr hp
  have hxy : x ^ 2 = (a ^ 2 + 4 * b) * y ^ 2 := by
    apply Int.natCast_inj.mp
    push_cast
    dsimp only [x, y]
    rw [Int.natAbs_sq, Int.natAbs_sq]
    exact hsq
  let d : ℚ := (x : ℚ) / y
  have hd2 : d ^ 2 = ((a ^ 2 + 4 * b : ℕ) : ℚ) := by
    dsimp [d]
    have hy' : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    field_simp [hy']
    have hq := congrArg (Nat.cast (R := ℚ)) hxy
    push_cast at hq ⊢
    linear_combination hq
  have hden : d.den = 1 := by
    have hden' := congrArg Rat.den hd2
    rw [Rat.den_pow, Rat.den_natCast] at hden'
    exact (Nat.pow_eq_one.mp hden').resolve_right (by decide)
  have hdnum : (d.num : ℚ) = d := Rat.intCast_num_of_den_eq_one hden
  let m : ℕ := d.num.natAbs
  have hm : m ^ 2 = a ^ 2 + 4 * b := by
    apply Int.natCast_inj.mp
    push_cast
    dsimp only [m]
    rw [Int.natAbs_sq]
    apply (Int.cast_injective (α := ℚ))
    push_cast
    have hq : d ^ 2 = (a : ℚ) ^ 2 + 4 * (b : ℚ) := by
      rw [hd2]
      push_cast
      rfl
    rw [hdnum]
    exact hq
  obtain ⟨c, hc⟩ := hba
  have hc0 : 0 < c := by
    by_contra! h0
    simp [show c = 0 by omega] at hc
    omega
  by_cases hc1 : c = 1
  · subst hc1
    rw [mul_one] at hc
    rw [hc] at hm
    rcases Nat.lt_trichotomy b 2 with hb1 | hb2 | _
    · have hb1' : b = 1 := by omega
      subst hb1'
      rcases le_or_gt m 2 with hm2 | hm2 <;> nlinarith
    · rw [hb2] at hm
      rcases le_or_gt m 3 with hm3 | hm3 <;> nlinarith
    · have hlo : b + 1 < m := by nlinarith
      have hhi : m < b + 2 := by nlinarith
      omega
  · have hc2 : 2 ≤ c := by omega
    have h4b : 4 * b ≤ 2 * a := by
      calc
        4 * b = 2 * (2 * b) := by ring
        _ ≤ 2 * (b * c) := by nlinarith only [hc2]
        _ = 2 * a := by rw [hc]
    have hlo : a < m := by nlinarith
    have hhi : m < a + 1 := by nlinarith
    omega

private lemma evalGenFun_reflect {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ∣ a)
    {q : ℚ} (hq : q ≠ 0) :
    (2 - (a : ℚ) * (-1 / (b * q))) /
        (1 - a * (-1 / (b * q)) - b * (-1 / (b * q)) ^ 2) =
      2 - (2 - a * q) / (1 - a * q - b * q ^ 2) := by
  have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hD := evalGenFun_denom_ne_zero ha hb hba q
  have hD' := evalGenFun_denom_ne_zero ha hb hba (-1 / (b * q))
  have hbq : (b : ℚ) * q ≠ 0 := mul_ne_zero hb' hq
  have hsub : 2 - (2 - (a : ℚ) * q) / (1 - a * q - b * q ^ 2) =
      (2 * (1 - a * q - b * q ^ 2) - (2 - a * q)) / (1 - a * q - b * q ^ 2) := by
    rw [eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
  rw [hsub, div_eq_div_iff hD' hD]
  field_simp [hb', hq, hbq]
  ring

private def lucasRatios {K : Type*} [Field K] (φ : ℤ[X] →+* K) (a b : ℕ) (q : K) : Prop :=
  (∃ i : ℕ, q = φ (𝔽[a, b] i) / φ (𝔽[a, b] (i + 1)) ∨
      q = φ (𝕃[a, b] i) / φ (𝕃[a, b] (i + 1)) ∨
      q = -φ (𝕃[a, b] (i + 1)) / (b * φ (𝕃[a, b] i))) ∨
    ∃ i : ℕ, 0 < i ∧ q = -φ (𝔽[a, b] (i + 1)) / (b * φ (𝔽[a, b] i))

-- The two specializations (inclusion into ℚ(X) and evaluation at 1) use the same
-- cancellation: the signed denominator is one of the two adjacent products.
private lemma ratios_of_signed_pell {K : Type*} [Field K] [CharZero K] (φ : ℤ[X] →+* K)
    {a b : ℕ} (hb : 0 < b) (r : ℕ) {z q : K} (hz : z ≠ 0)
    (hL : φ (C (a : ℤ) * X) * (z - b ^ r) + 2 * b * z * q = φ (𝕃[a, b] (2 * r + 1)) ∨
      φ (C (a : ℤ) * X) * (z - b ^ r) + 2 * b * z * q = -φ (𝕃[a, b] (2 * r + 1)))
    (hF : z - b ^ r = φ (𝔽[a, b] (2 * r + 1)) ∨ z - b ^ r = -φ (𝔽[a, b] (2 * r + 1))) :
    lucasRatios φ a b q := by
  let f := fun n => φ (𝔽[a, b] n)
  let l := fun n => φ (𝕃[a, b] n)
  have hb' : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  suffices ∃ d : K, d ≠ 0 ∧ (d = f (r + 1) * l r ∨ d = f r * l (r + 1)) ∧
      (d * q = f r * l r ∨ b * d * q = -(f (r + 1) * l (r + 1))) by
    obtain ⟨d, hd, rfl | rfl, hq⟩ := this
    · obtain ⟨hf, hl⟩ := mul_ne_zero_iff.mp hd
      rcases hq with hq | hq
      · refine Or.inl ⟨r, Or.inl ((eq_div_iff hf).mpr ?_)⟩
        apply mul_right_cancel₀ hl
        linear_combination hq
      · refine Or.inl ⟨r, Or.inr (Or.inr ((eq_div_iff (mul_ne_zero hb' hl)).mpr ?_))⟩
        apply mul_left_cancel₀ hf
        linear_combination hq
    · obtain ⟨hf, hl⟩ := mul_ne_zero_iff.mp hd
      rcases hq with hq | hq
      · refine Or.inl ⟨r, Or.inr (Or.inl ((eq_div_iff hl).mpr ?_))⟩
        apply mul_left_cancel₀ hf
        linear_combination hq
      · have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp [f] at hf)
        refine Or.inr ⟨r, hr, (eq_div_iff (mul_ne_zero hb' hf)).mpr ?_⟩
        apply mul_right_cancel₀ hl
        linear_combination hq
  have hCb : φ (C (b : ℤ)) = b := by rw [map_natCast C, map_natCast φ]
  have hodd : l (2 * r + 1) = φ (C (a : ℤ) * X) * f (2 * r + 1) + 2 * b * (f r * l r) := by
    dsimp only [l, f]
    rw [lucasPoly_odd_eq, fibPoly_two_mul]
    simp only [map_add, map_mul, map_ofNat, hCb]
  have hadd : l (2 * r + 1) + φ (C (a : ℤ) * X) * f (2 * r + 1) =
      2 * (f (r + 1) * l (r + 1)) := by
    have h := lucasPoly_odd_add_eq a b r
    rw [← Nat.mul_succ, fibPoly_two_mul] at h
    dsimp only [l, f]
    rw [← map_mul, ← map_add, h, map_mul, map_ofNat, map_mul]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rcases hF with hF | hF
  · refine ⟨z, hz, ?_, ?_⟩
    · have h := congrArg φ (fibPoly_two_mul_add_one_add a b r)
      rw [map_add, map_pow C, map_pow φ, hCb, ← hF, sub_add_cancel] at h
      split_ifs at h
      · exact Or.inl (h.trans (map_mul φ _ _))
      · exact Or.inr (h.trans (map_mul φ _ _))
    · rcases hL with hL | hL
      · left
        apply mul_left_cancel₀ (mul_ne_zero h2 hb')
        linear_combination hL - φ (C (a : ℤ) * X) * hF + hodd
      · right
        apply mul_left_cancel₀ h2
        linear_combination hL - φ (C (a : ℤ) * X) * hF - hadd
  · refine ⟨-z, neg_ne_zero.mpr hz, ?_, ?_⟩
    · have h := congrArg φ (fibPoly_two_mul_add_one_sub a b r)
      rw [map_sub, map_pow C, map_pow φ, hCb,
        show φ (𝔽[a, b] (2 * r + 1)) - (b : K) ^ r = -z by linear_combination hF] at h
      split_ifs at h
      · exact Or.inr (h.trans (map_mul φ _ _))
      · exact Or.inl (h.trans (map_mul φ _ _))
    · rcases hL with hL | hL
      · right
        apply mul_left_cancel₀ h2
        linear_combination -hL + φ (C (a : ℤ) * X) * hF - hadd
      · left
        apply mul_left_cancel₀ (mul_ne_zero h2 hb')
        linear_combination -hL + φ (C (a : ℤ) * X) * hF + hodd

-- Clear the denominator before specializing, so divisibility in ℤ[X] supplies
-- both a polynomial witness and (by evaluation at 1) an integer witness.
private lemma lucas_mem_of_ratios {K : Type*} [Field K] (φ : ℤ[X] →+* K)
    {a b : ℕ} (hba : b ∣ a)
    (hf : ∀ i, φ (𝔽[a, b] (i + 1)) ≠ 0) (hl : ∀ i, φ (𝕃[a, b] i) ≠ 0)
    (hD : ∀ t : K, 1 - φ (C (a : ℤ) * X) * t - b * t ^ 2 ≠ 0)
    (href : ∀ t : K, t ≠ 0 →
      (2 - φ (C (a : ℤ) * X) * (-1 / (b * t))) /
        (1 - φ (C (a : ℤ) * X) * (-1 / (b * t)) - b * (-1 / (b * t)) ^ 2) =
      2 - (2 - φ (C (a : ℤ) * X) * t) / (1 - φ (C (a : ℤ) * X) * t - b * t ^ 2))
    {q : K} (hq : lucasRatios φ a b q) :
    ∃ P : ℤ[X], (2 - φ (C (a : ℤ) * X) * q) / (1 - φ (C (a : ℤ) * X) * q - b * q ^ 2) = φ P := by
  let g := fun t : K => (2 - φ (C (a : ℤ) * X) * t) / (1 - φ (C (a : ℤ) * X) * t - b * t ^ 2)
  have value (u v : ℤ[X]) (hv : φ v ≠ 0)
      (hdvd : polyForm a b u v ∣ v * (2 * v - C (a : ℤ) * X * u)) :
      ∃ P : ℤ[X], g (φ u / φ v) = φ P := by
    obtain ⟨P, hP⟩ := hdvd
    refine ⟨P, (div_eq_iff (hD _)).mpr ?_⟩
    have h := congrArg φ hP
    have hCb : φ (C (b : ℤ)) = b := by rw [map_natCast C, map_natCast φ]
    simp only [polyForm, map_mul, map_pow, map_sub, map_ofNat, hCb] at h
    rw [map_mul φ]
    field_simp [hv]
    linear_combination h
  have fib_val (i : ℕ) : ∃ P : ℤ[X], g (φ (𝔽[a, b] i) / φ (𝔽[a, b] (i + 1))) = φ P := by
    apply value _ _ (hf i)
    rw [polyForm_fib, ← lucasPoly_eq]
    exact fibPoly_dvd_fib_mul_lucas hba i
  have lucas_val (i : ℕ) : ∃ P : ℤ[X], g (φ (𝕃[a, b] i) / φ (𝕃[a, b] (i + 1))) = φ P := by
    apply value _ _ (hl (i + 1))
    have hden : polyForm a b (𝕃[a, b] i) (𝕃[a, b] (i + 1)) =
        -((C (a : ℤ) * X) ^ 2 + C (4 * (b : ℤ))) * C ((-(b : ℤ)) ^ i) := by
      unfold polyForm
      rw [← lucasPoly_cassini, generalizedFibonacciPolynomial_add_two]
      ring
    rw [hden, lucasPoly_succ, neg_mul, neg_dvd, mul_left_comm]
    exact mul_dvd_mul_left _ (fibPoly_dvd_lucas_mul_fib hba i)
  have reflect (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) (h : ∃ P : ℤ[X], g (u / v) = φ P) :
      ∃ P : ℤ[X], g (-v / (b * u)) = φ P := by
    obtain ⟨P, hP⟩ := h
    refine ⟨2 - P, ?_⟩
    have he : -1 / (b * (u / v)) = -v / (b * u) := by
      rw [← mul_div_assoc, div_div_eq_mul_div, neg_one_mul]
    rw [← he, map_sub, map_ofNat, ← hP]
    exact href _ (div_ne_zero hu hv)
  rcases hq with ⟨i, rfl | rfl | rfl⟩ | ⟨i, hi, rfl⟩
  · exact fib_val i
  · exact lucas_val i
  · exact reflect _ _ (hl i) (hl (i + 1)) (lucas_val i)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact reflect _ _ (hf j) (hf (j + 1)) (fib_val (j + 1))

end FibPolyGenFun

open FibPolyGenFun

@[expose] public section

/-- **Integer-polynomial values of the Fibonacci polynomial generating function.** Let $a$ and $b$
be positive integers with $b \mid a$, let $F_i(x) \in \mathbb{Z}[x]$ be the polynomials with
$F_0 = 0$, $F_1 = 1$ and $F_{i+2} = ax\,F_{i+1} + b\,F_i$ for all $i \ge 0$, and let
$f(x, t) = t / (1 - axt - bt^2)$. For a rational function $q(x) \in \mathbb{Q}(x)$, the rational
function $f(x, q(x))$ is a polynomial with integer coefficients if and only if
$q(x) = F_i(x) / F_{i+1}(x)$ for some $i \in \mathbb{N}$ or
$q(x) = -F_{i+1}(x) / (b F_i(x))$ for some $i \ge 1$.

Source: Yuji Tsuno, *Polynomial Values with Integer Coefficients for the Generating Functions of
Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024), Article tsuno05142024, Theorem 1.2
(`fq-2024-tsuno05142024-thm-1.2`). -/
public theorem fibonacciPolyGenFun_mem_intPoly_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hba : b ∣ a) (q : RatFunc ℚ) :
    (∃ P : ℤ[X], q / (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) = ι P) ↔
      (∃ i : ℕ, q = ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) ∨
        ∃ i : ℕ, 0 < i ∧ q = -ι (𝔽[a, b] (i + 1)) / ((b : RatFunc ℚ) * ι (𝔽[a, b] i)) := by
  constructor
  · exact fibPolyGenFun_mem_forward ha hb hba
  · have forward_ratio (i : ℕ) :
        ∃ P : ℤ[X], (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) /
            (1 - (a : RatFunc ℚ) * RatFunc.X * (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) -
              (b : RatFunc ℚ) * (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) ^ 2) = ι P := by
      have hF₁ : (ι (𝔽[a, b] (i + 1)) : RatFunc ℚ) ≠ 0 := iota_ne_zero (fib_ne_zero ha i)
      have hcas : C ((-(b : ℤ)) ^ i) ∣ 𝔽[a, b] (i + 1) * 𝔽[a, b] i := by
        rcases Nat.even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [show r + r = 2 * r by omega]
          obtain ⟨he, ho⟩ := fibPoly_even_odd_dvd hba r
          have hp := mul_dvd_mul ho he
          rw [← C_mul, ← pow_add, show r + r = 2 * r by omega] at hp
          rw [Even.neg_pow (even_two_mul r)]
          exact hp
        · obtain ⟨_, ho⟩ := fibPoly_even_odd_dvd hba r
          obtain ⟨he', _⟩ := fibPoly_even_odd_dvd hba (r + 1)
          rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega] at he'
          have hp := mul_dvd_mul he' ho
          rw [← C_mul, ← pow_add, show r + 1 + r = 2 * r + 1 by omega] at hp
          rw [Odd.neg_pow (odd_two_mul_add_one r), C_neg]
          exact neg_dvd.mpr hp
      obtain ⟨P, hP⟩ := hcas
      refine ⟨P, ?_⟩
      have hden_id := polyForm_fib a b i
      unfold polyForm at hden_id
      have hden_ne : (ι (C ((-(b : ℤ)) ^ i)) : RatFunc ℚ) ≠ 0 :=
        iota_ne_zero (C_ne_zero.mpr (pow_ne_zero _
          (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hb.ne'))))
      have hdiv : 1 - (a : RatFunc ℚ) * RatFunc.X * (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) -
          (b : RatFunc ℚ) * (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) ^ 2 =
          ι (C ((-(b : ℤ)) ^ i)) / (ι (𝔽[a, b] (i + 1))) ^ 2 := by
        rw [← hden_id]
        simp only [iota_sub, iota_pow, iota_mul, iota_C_nat, iota_X]
        field_simp [hF₁]
      have hdiv' : (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) /
          (ι (C ((-(b : ℤ)) ^ i)) / (ι (𝔽[a, b] (i + 1))) ^ 2) =
          ι (𝔽[a, b] (i + 1) * 𝔽[a, b] i) / ι (C ((-(b : ℤ)) ^ i)) := by
        rw [iota_mul]
        field_simp [hF₁, hden_ne]
      rw [hdiv, hdiv', div_eq_iff hden_ne, ← iota_mul, hP, mul_comm]
    rintro (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact forward_ratio i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      let q' : RatFunc ℚ := ι (𝔽[a, b] (j + 1)) / ι (𝔽[a, b] (j + 2))
      have hF₀ : (ι (𝔽[a, b] (j + 1)) : RatFunc ℚ) ≠ 0 := iota_ne_zero (fib_ne_zero ha j)
      have hF₁ : (ι (𝔽[a, b] (j + 2)) : RatFunc ℚ) ≠ 0 := iota_ne_zero (fib_ne_zero ha (j + 1))
      have hq' : q' ≠ 0 := div_ne_zero hF₀ hF₁
      have hb' : (b : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      have href : -ι (𝔽[a, b] (j + 2)) / ((b : RatFunc ℚ) * ι (𝔽[a, b] (j + 1))) =
          -1 / ((b : RatFunc ℚ) * q') := by
        dsimp [q']
        field_simp [hb', hF₀, hF₁]
      rw [href, fibPolyGenFun_reflect ha hb hq']
      exact forward_ratio (j + 1)

/-- **Integer-polynomial values of the Lucas polynomial generating function.** Let $a$ and $b$ be
positive integers with $b \mid a$, let $F_i(x), L_i(x) \in \mathbb{Z}[x]$ be the polynomials with
$F_0 = 0$, $F_1 = 1$, $L_0 = 2$, $L_1 = ax$ and $G_{i+2} = ax\,G_{i+1} + b\,G_i$ for $G = F, L$
and all $i \ge 0$, and let $l(x, t) = (2 - axt) / (1 - axt - bt^2)$. For a rational function
$q(x) \in \mathbb{Q}(x)$, the rational function $l(x, q(x))$ is a polynomial with integer
coefficients if and only if $q(x)$ is one of $F_i(x) / F_{i+1}(x)$, $L_i(x) / L_{i+1}(x)$ and
$-L_{i+1}(x) / (b L_i(x))$ for some $i \in \mathbb{N}$, or $q(x) = -F_{i+1}(x) / (b F_i(x))$ for
some $i \ge 1$.

Source: Yuji Tsuno, *Polynomial Values with Integer Coefficients for the Generating Functions of
Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024), Article tsuno05142024, Theorem 1.3
(`fq-2024-tsuno05142024-thm-1.3`). -/
public theorem lucasPolyGenFun_mem_intPoly_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hba : b ∣ a) (q : RatFunc ℚ) :
    (∃ P : ℤ[X], (2 - (a : RatFunc ℚ) * RatFunc.X * q) /
        (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) = ι P) ↔
      (∃ i : ℕ, q = ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1)) ∨
          q = ι (𝕃[a, b] i) / ι (𝕃[a, b] (i + 1)) ∨
          q = -ι (𝕃[a, b] (i + 1)) / ((b : RatFunc ℚ) * ι (𝕃[a, b] i))) ∨
        ∃ i : ℕ, 0 < i ∧ q = -ι (𝔽[a, b] (i + 1)) / ((b : RatFunc ℚ) * ι (𝔽[a, b] i)) := by
  have hb' : (b : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  let φ := (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hA : φ (C (a : ℤ) * X) = (a : RatFunc ℚ) * RatFunc.X := by
    change ι (C (a : ℤ) * X) = _
    rw [iota_mul, iota_C_nat, iota_X]
  constructor
  · rintro ⟨P, hP⟩
    have hD := polyGenFun_denom_ne_zero ha hb q
    have hPeq : 2 - (a : RatFunc ℚ) * RatFunc.X * q =
        ι P * (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) :=
      (div_eq_iff hD).mp hP
    by_cases hP0 : P = 0
    · subst hP0
      rw [iota_zero, zero_mul, sub_eq_zero] at hPeq
      have hAX : (a : RatFunc ℚ) * RatFunc.X ≠ 0 := by
        simpa [iota_C_nat, iota_X, iota_mul] using
          iota_ne_zero (mul_ne_zero (C_ne_zero.mpr (Int.natCast_ne_zero.mpr ha.ne')) X_ne_zero)
      refine Or.inl ⟨0, Or.inr (Or.inl ?_)⟩
      rw [generalizedFibonacciPolynomial_zero, generalizedFibonacciPolynomial_one,
        iota_two, iota_mul, iota_C_nat, iota_X]
      exact (eq_div_iff hAX).mpr (by linear_combination -hPeq)
    let R : RatFunc ℚ := (a : RatFunc ℚ) * RatFunc.X * (ι P - 1) + 2 * (b : RatFunc ℚ) * ι P * q
    have hRsq : R ^ 2 = ((a : RatFunc ℚ) ^ 2 * RatFunc.X ^ 2 + 4 * (b : RatFunc ℚ)) *
        (ι P - 1) ^ 2 - 4 * (b : RatFunc ℚ) := by
      dsimp only [R]
      linear_combination 4 * (b : RatFunc ℚ) * ι P * hPeq
    let Q₀ : ℚ[X] := (P - 1).map (Int.castRingHom ℚ)
    let M : ℚ[X] := (C ((a : ℚ) ^ 2) * X ^ 2 + C (4 * (b : ℚ))) * Q₀ ^ 2 +
      C (4 * (-(b : ℚ)) ^ 1)
    have hRM : R ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) M := by
      rw [hRsq]
      dsimp only [M, Q₀]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
        Polynomial.map_sub, Polynomial.map_one, RatFunc.algebraMap_X, pow_one, map_natCast]
      ring
    have hRden : R.denom = 1 := by
      rw [← (RatFunc.monic_denom R).isUnit_iff]
      have hnum : R.num ^ 2 = M * R.denom ^ 2 := by
        apply RatFunc.algebraMap_injective ℚ
        rw [map_pow, map_mul, map_pow, ← hRM]
        have hnd := RatFunc.num_div_denom R
        have hd0 : algebraMap ℚ[X] (RatFunc ℚ) R.denom ≠ 0 :=
          RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R)
        have h' : algebraMap ℚ[X] (RatFunc ℚ) R.num = R * algebraMap ℚ[X] (RatFunc ℚ) R.denom :=
          (div_eq_iff hd0).mp hnd
        rw [h']
        ring
      have hdvd : R.denom ^ 2 ∣ R.num ^ 2 := ⟨M, by rw [hnum, mul_comm]⟩
      have hcop : IsCoprime (R.num ^ 2) (R.denom ^ 2) :=
        (RatFunc.isCoprime_num_denom R).pow_left.pow_right
      obtain ⟨s, t, hst⟩ := hcop
      have hunit2 : IsUnit (R.denom ^ 2) :=
        isUnit_of_dvd_one (hst ▸ dvd_add (dvd_mul_of_dvd_right hdvd s) (dvd_mul_left _ t))
      exact isUnit_of_dvd_unit (dvd_pow_self _ (by decide)) hunit2
    let P₀ : ℚ[X] := R.num
    have hR : algebraMap ℚ[X] (RatFunc ℚ) P₀ = R := by
      simpa [P₀, hRden] using RatFunc.num_div_denom R
    have hpell₀ : P₀ ^ 2 - (C ((a : ℚ) ^ 2) * X ^ 2 + C (4 * (b : ℚ))) * Q₀ ^ 2 =
        C (4 * (-(b : ℚ)) ^ 1) := by
      apply RatFunc.algebraMap_injective ℚ
      rw [map_sub, map_pow, map_mul, map_pow, hR, hRsq]
      dsimp only [Q₀]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
        Polynomial.map_sub, Polynomial.map_one, RatFunc.algebraMap_X, pow_one, map_natCast]
      ring
    let P₁ : ℚ[X] := if 0 ≤ P₀.leadingCoeff then P₀ else -P₀
    let Q₁ : ℚ[X] := if 0 ≤ Q₀.leadingCoeff then Q₀ else -Q₀
    have hP₁ : 0 ≤ P₁.leadingCoeff := by
      dsimp only [P₁]
      split_ifs with h
      · exact h
      · rw [leadingCoeff_neg]; linarith
    have hQ₁ : 0 ≤ Q₁.leadingCoeff := by
      dsimp only [Q₁]
      split_ifs with h
      · exact h
      · rw [leadingCoeff_neg]; linarith
    have hpell₁ : P₁ ^ 2 - (C ((a : ℚ) ^ 2) * X ^ 2 + C (4 * (b : ℚ))) * Q₁ ^ 2 =
        C (4 * (-(b : ℚ)) ^ 1) := by
      have hp1 : P₁ ^ 2 = P₀ ^ 2 := by dsimp [P₁]; split_ifs <;> ring
      have hq1 : Q₁ ^ 2 = Q₀ ^ 2 := by dsimp [Q₁]; split_ifs <;> ring
      rw [hp1, hq1]
      exact hpell₀
    obtain ⟨n, hLn, hFn, hn⟩ := fibLucasPoly_of_pell_eq ha hb hP₁ hQ₁ (r₀ := 1) (by decide) hpell₁
    let r := n / 2
    have hnr : n = 2 * r + 1 := by omega
    rw [hnr] at hLn hFn
    have hrdiv : (2 * r + 1) / 2 = r := by omega
    rw [hrdiv] at hLn hFn
    let B : RatFunc ℚ := (b : RatFunc ℚ) ^ r
    have hB : B ≠ 0 := pow_ne_zero r hb'
    have hPne : (ι P : RatFunc ℚ) ≠ 0 := iota_ne_zero hP0
    have hBP : B * ι P ≠ 0 := mul_ne_zero hB hPne
    have hLn' : B * algebraMap ℚ[X] (RatFunc ℚ) P₁ = ι (𝕃[a, b] (2 * r + 1)) := by
      have := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hLn
      simpa only [map_mul, RatFunc.algebraMap_C, map_pow, map_natCast] using this
    have hFn' : B * algebraMap ℚ[X] (RatFunc ℚ) Q₁ = ι (𝔽[a, b] (2 * r + 1)) := by
      have := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hFn
      simpa only [map_mul, RatFunc.algebraMap_C, map_pow, map_natCast] using this
    have hQ₀' : algebraMap ℚ[X] (RatFunc ℚ) Q₀ = ι P - 1 := by
      dsimp only [Q₀]
      simp only [Polynomial.map_sub, Polynomial.map_one, map_sub, map_one]
    have hcoord : B * algebraMap ℚ[X] (RatFunc ℚ) P₀ =
        φ (C (a : ℤ) * X) * (B * ι P - B) + 2 * (b : RatFunc ℚ) * (B * ι P) * q := by
      rw [hA, hR]
      dsimp only [R]
      ring
    refine ratios_of_signed_pell φ (a := a) hb r hBP ?_ ?_
    · rw [← hcoord]
      dsimp only [P₁] at hLn'
      split_ifs at hLn'
      · exact Or.inl hLn'
      · rw [map_neg, mul_neg, neg_eq_iff_eq_neg] at hLn'
        exact Or.inr hLn'
    · rw [show B * ι P - B = B * algebraMap ℚ[X] (RatFunc ℚ) Q₀ by rw [hQ₀']; ring]
      dsimp only [Q₁] at hFn'
      split_ifs at hFn'
      · exact Or.inl hFn'
      · rw [map_neg, mul_neg, neg_eq_iff_eq_neg] at hFn'
        exact Or.inr hFn'
  · intro hq
    rw [← hA]
    refine lucas_mem_of_ratios φ hba (fun i => iota_ne_zero (fib_ne_zero ha i))
      (fun i => iota_ne_zero (lucas_ne_zero ha i)) ?_ ?_ hq
    · rw [hA]
      exact polyGenFun_denom_ne_zero ha hb
    · rw [hA]
      exact fun _ ht => lucasPolyGenFun_reflect ha hb ht

/-- **Integer values of the generalized Lucas generating function at rationals.** Let $a$ and $b$
be positive integers with $b \mid a$, and let $F_i(x), L_i(x) \in \mathbb{Z}[x]$ be the
polynomials with $F_0 = 0$, $F_1 = 1$, $L_0 = 2$, $L_1 = ax$ and
$G_{i+2} = ax\,G_{i+1} + b\,G_i$ for $G = F, L$ and all $i \ge 0$. For a rational number $q$, the
number $(2 - aq) / (1 - aq - bq^2)$ is an integer if and only if $q$ is one of
$F_i(1) / F_{i+1}(1)$, $L_i(1) / L_{i+1}(1)$ and $-L_{i+1}(1) / (b L_i(1))$ for some
$i \in \mathbb{N}$, or $q = -F_{i+1}(1) / (b F_i(1))$ for some $i \ge 1$.

Source: Yuji Tsuno, *Polynomial Values with Integer Coefficients for the Generating Functions of
Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024), Article tsuno05142024, Theorem 1.5
(`fq-2024-tsuno05142024-thm-1.5`). -/
public theorem lucasGenFun_eval_isInt_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hba : b ∣ a) (q : ℚ) :
    (∃ n : ℤ, (2 - a * q) / (1 - a * q - b * q ^ 2) = n) ↔
      (∃ i : ℕ, q = (((𝔽[a, b] i).eval 1 : ℤ) : ℚ) / (((𝔽[a, b] (i + 1)).eval 1 : ℤ) : ℚ) ∨
          q = (((𝕃[a, b] i).eval 1 : ℤ) : ℚ) / (((𝕃[a, b] (i + 1)).eval 1 : ℤ) : ℚ) ∨
          q = -(((𝕃[a, b] (i + 1)).eval 1 : ℤ) : ℚ) / (b * (((𝕃[a, b] i).eval 1 : ℤ) : ℚ))) ∨
        ∃ i : ℕ, 0 < i ∧
          q = -(((𝔽[a, b] (i + 1)).eval 1 : ℤ) : ℚ) / (b * (((𝔽[a, b] i).eval 1 : ℤ) : ℚ)) := by
  have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  let f : ℕ → ℚ := fun n => (((𝔽[a, b] n).eval 1 : ℤ) : ℚ)
  let l : ℕ → ℚ := fun n => (((𝕃[a, b] n).eval 1 : ℤ) : ℚ)
  let φ := (Int.castRingHom ℚ).comp (evalRingHom (1 : ℤ))
  constructor
  · rintro ⟨z, hz⟩
    have hD := evalGenFun_denom_ne_zero ha hb hba q
    have hzD : 2 - (a : ℚ) * q = (z : ℚ) * (1 - a * q - b * q ^ 2) := (div_eq_iff hD).mp hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [Int.cast_zero, zero_mul, sub_eq_zero] at hzD
      have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      refine Or.inl ⟨0, Or.inr (Or.inl ?_)⟩
      change q = l 0 / l 1
      have hl0 : l 0 = 2 := by simp [l]
      have hl1 : l 1 = a := by simp [l]
      rw [hl0, hl1]
      exact (eq_div_iff ha').mpr (by linear_combination -hzD)
    let p : ℚ := (a : ℚ) * (z - 1) + 2 * b * z * q
    let Q_int : ℤ := z - 1
    let k : ℤ := (a ^ 2 + 4 * (b : ℤ)) * Q_int ^ 2 - 4 * b
    have hp₂ : p ^ 2 = (k : ℚ) := by
      dsimp only [p, k, Q_int]
      push_cast
      linear_combination 4 * (b : ℚ) * z * hzD
    have hden : p.den = 1 := by
      have h := congrArg Rat.den hp₂
      rw [Rat.den_pow, Rat.den_intCast] at h
      exact (Nat.pow_eq_one.mp h).resolve_right (by decide)
    have hpnum : (p.num : ℚ) = p := Rat.intCast_num_of_den_eq_one hden
    let P_int : ℤ := p.num
    have hpell_int : P_int ^ 2 - (a ^ 2 + 4 * (b : ℤ)) * Q_int ^ 2 = -4 * b := by
      apply (Int.cast_injective (α := ℚ))
      push_cast
      change (P_int : ℚ) ^ 2 - _ = _
      rw [hpnum, hp₂]
      dsimp only [k]
      push_cast
      ring
    let P : ℕ := P_int.natAbs
    let Q : ℕ := Q_int.natAbs
    have hpell : (P : ℤ) ^ 2 - (a ^ 2 + 4 * b) * Q ^ 2 = -4 * b := by
      simpa only [P, Q, Int.natAbs_sq] using hpell_int
    obtain ⟨r, hL, hF⟩ := fibLucas_odd_of_pell_eq ha hb hba hpell
    let B : ℚ := (b : ℚ) ^ r
    have hB : B ≠ 0 := pow_ne_zero r hb'
    have hBz : B * (z : ℚ) ≠ 0 := mul_ne_zero hB (Int.cast_ne_zero.mpr hz0)
    have hcoord : B * (P_int : ℚ) = φ (C (a : ℤ) * X) * (B * z - B) + 2 * b * (B * z) * q := by
      have hp' : (P_int : ℚ) = p := hpnum
      rw [hp']
      simp [φ, p]
      ring
    have hLq : B * (P : ℚ) = l (2 * r + 1) := by
      simpa only [B, l, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
        congrArg (Int.cast (R := ℚ)) hL
    have hFq : B * (Q : ℚ) = f (2 * r + 1) := by
      simpa only [B, f, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
        congrArg (Int.cast (R := ℚ)) hF
    refine ratios_of_signed_pell φ (a := a) hb r hBz ?_ ?_
    · rw [← hcoord]
      rcases Int.natAbs_eq P_int with h | h
      · exact Or.inl (by rw [h]; exact hLq)
      · exact Or.inr (by rw [h, Int.cast_neg, Int.cast_natCast, mul_neg, hLq]; rfl)
    · rw [show B * (z : ℚ) - B = B * (Q_int : ℚ) by dsimp [Q_int]; push_cast; ring]
      rcases Int.natAbs_eq Q_int with h | h
      · exact Or.inl (by rw [h]; exact hFq)
      · exact Or.inr (by rw [h, Int.cast_neg, Int.cast_natCast, mul_neg, hFq]; rfl)
  · intro hq
    have hA : φ (C (a : ℤ) * X) = (a : ℚ) := by simp [φ]
    have hf : ∀ i, φ (𝔽[a, b] (i + 1)) ≠ 0 := fun i =>
      Int.cast_ne_zero.mpr (fib_eval_one_pos (b := b) ha i).ne'
    have hl : ∀ i, φ (𝕃[a, b] i) ≠ 0 := fun i =>
      Int.cast_ne_zero.mpr (lucas_eval_one_pos (b := b) ha i).ne'
    have hD : ∀ t : ℚ, 1 - φ (C (a : ℤ) * X) * t - b * t ^ 2 ≠ 0 := by
      rw [hA]
      exact evalGenFun_denom_ne_zero ha hb hba
    obtain ⟨P, hP⟩ := lucas_mem_of_ratios φ hba hf hl hD
      (by rw [hA]; exact fun _ ht => evalGenFun_reflect ha hb hba ht) (q := q) hq
    rw [hA] at hP
    exact ⟨P.eval 1, hP⟩

end

end MetaMathlibExt
