/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-!
# The Euler derivative and the polynomial of a Turán configuration

For a monic polynomial `P` of degree `N`, two differential identities restrict its
nonzero coefficients to the indices `0`, `N / 2` (when `N` is even) and `N`.
The key observation is that the quotient `Q` in `P * Q = (D P) ^ 2 - C c * X ^ N`
satisfies `D Q = C N * Q`. The operator `D = X d/dX` acts diagonally on monomials.

The classification in `shape` is the polynomial step of the proof of
[Erdős Problem 974](https://www.erdosproblems.com/974).
-/

open Polynomial

namespace MathlibExt.Analysis.TuranRuns

/-- The Euler derivative of a complex polynomial. -/
@[expose] public noncomputable def D (P : ℂ[X]) : ℂ[X] := X * derivative P

/-- The Euler derivative satisfies the product rule. -/
public lemma D_mul (P Q : ℂ[X]) : D (P * Q) = D P * Q + P * D Q := by
  simp only [D, derivative_mul]
  ring

/-- The Euler derivative commutes with subtraction. -/
public lemma D_sub (P Q : ℂ[X]) : D (P - Q) = D P - D Q := by
  simp only [D, map_sub, mul_sub]

/-- A constant has zero Euler derivative. -/
public lemma D_C (z : ℂ) : D (C z) = 0 := by
  simp [D]

/-- A monomial is an eigenvector of the Euler derivative. -/
public lemma D_X_pow (N : ℕ) : D (X ^ N) = C (N : ℂ) * X ^ N := by
  cases N with
  | zero => simp [D]
  | succ n =>
    rw [D, derivative_X_pow_succ, Nat.cast_succ, pow_succ]
    ring

/-- The Euler derivative multiplies each coefficient by its index. -/
public lemma coeff_D (P : ℂ[X]) (j : ℕ) : (D P).coeff j = j * P.coeff j := by
  cases j with
  | zero => simp [D]
  | succ j => rw [D, coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

/-- The Euler derivative does not increase the degree. -/
public lemma natDegree_D_le (P : ℂ[X]) : (D P).natDegree ≤ P.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [coeff_D, coeff_eq_zero_of_natDegree_lt hj, mul_zero]

private lemma quotient_identity {P Q : ℂ[X]} {N : ℕ} {c : ℂ} (hne : P ≠ 0)
    (hP : P * Q = (D P) ^ 2 - C c * X ^ N)
    (hQ : Q = 2 * D (D P) - C (N : ℂ) * D P) :
    D Q = C (N : ℂ) * Q := by
  apply mul_left_cancel₀ hne
  calc
    P * D Q = D (P * Q) - D P * Q := by rw [D_mul, add_sub_cancel_left]
    _ = C (N : ℂ) * ((D P) ^ 2 - C c * X ^ N) := by
      rw [hP, hQ, D_sub, sq, D_mul, D_mul (C c), D_C, D_X_pow]
      ring
    _ = P * (C (N : ℂ) * Q) := by rw [← hP, mul_left_comm]

private lemma coeff_vanishes {P Q : ℂ[X]} {N : ℕ}
    (hQ : Q = 2 * D (D P) - C (N : ℂ) * D P)
    (he : D Q = C (N : ℂ) * Q)
    (j : ℕ) (hj : j ≠ 0) (ht : j ≠ N) (hh : 2 * j ≠ N) :
    P.coeff j = 0 := by
  have he' := congrArg (fun R : ℂ[X] => R.coeff j) he
  change (D Q).coeff j = (C (N : ℂ) * Q).coeff j at he'
  rw [coeff_D, coeff_C_mul] at he'
  have hprod : ((j : ℂ) - N) * (2 * (j : ℂ) - N) * j * P.coeff j = 0 := by
    calc
      _ = j * Q.coeff j - N * Q.coeff j := by
        rw [hQ, coeff_sub, ← C_ofNat 2,
          coeff_C_mul, coeff_C_mul, coeff_D, coeff_D]
        ring
      _ = 0 := sub_eq_zero.mpr he'
  have hj' : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  have ht' : (j : ℂ) ≠ N := by exact_mod_cast ht
  have hh' : (2 : ℂ) * j ≠ N := by exact_mod_cast hh
  exact (mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ht') (sub_ne_zero.mpr hh')) hj')

/-- The two differential identities determine a monic polynomial with a root at one
up to its constant term in even degree. -/
public lemma shape {P Q : ℂ[X]} {N : ℕ} {c : ℂ} (hN : 0 < N)
    (hP : P * Q = (D P) ^ 2 - C c * X ^ N)
    (hQ : Q = 2 * D (D P) - C (N : ℂ) * D P)
    (hm : P.Monic) (hd : P.natDegree = N) (hone : P.eval 1 = 0) :
    (Odd N → P = X ^ N - 1) ∧
      (Even N → P = (X ^ (N / 2) - 1) * (X ^ (N / 2) - C (P.eval 0))) := by
  have hlead : P.coeff N = 1 := hd ▸ hm.coeff_natDegree
  have hs := coeff_vanishes hQ (quotient_identity hm.ne_zero hP hQ)
  constructor
  · rintro ⟨m, hm'⟩
    have heq : P = X ^ N + C (P.coeff 0) := by
      ext j
      rw [coeff_add, coeff_X_pow, coeff_C]
      by_cases hj : j = 0
      · subst j
        simp [hN.ne]
      by_cases ht : j = N
      · subst j
        simp [hN.ne', hlead]
      simp [hj, ht, hs j hj ht (by omega)]
    rw [heq, eval_add, eval_pow, eval_X, one_pow, eval_C] at hone
    rw [heq, eq_neg_of_add_eq_zero_right hone, map_neg, map_one, sub_eq_add_neg]
  · rintro ⟨m, hm'⟩
    have hmid : 0 < N / 2 := by omega
    have hlt : N / 2 < N := by omega
    have heq : P = X ^ N + C (P.coeff (N / 2)) * X ^ (N / 2) + C (P.coeff 0) := by
      ext j
      rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
      by_cases hj : j = 0
      · subst j
        simp [hN.ne, hmid.ne]
      by_cases ht : j = N
      · subst j
        simp [hN.ne', hlt.ne', hlead]
      by_cases hh : j = N / 2
      · subst j
        simp [hmid.ne', hlt.ne]
      simp [hj, ht, hh, hs j hj ht (by omega)]
    rw [heq, eval_add, eval_add, eval_mul, eval_pow, eval_pow, eval_X,
      one_pow, one_pow, eval_C, eval_C, mul_one] at hone
    have hcoeff : P.coeff (N / 2) = -(1 + P.coeff 0) := by
      apply eq_neg_of_add_eq_zero_left
      rw [add_left_comm, ← add_assoc]
      exact hone
    have hpow : (X : ℂ[X]) ^ N = X ^ (N / 2) * X ^ (N / 2) := by
      rw [← pow_add, show N / 2 + N / 2 = N by omega]
    rw [← coeff_zero_eq_eval_zero]
    conv_lhs => rw [heq, hcoeff, map_neg, map_add, map_one, hpow]
    ring

end MathlibExt.Analysis.TuranRuns
