/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Hermite index shifts modulo odd integers

First reduce the coefficients of $\mathrm{He}_m$ modulo $m$. The raising operator
$X - d/dX$ then commutes with multiplication by $X^m$ modulo $m$.
-/

namespace Polynomial

open scoped Nat

private lemma odd_dvd_doubleFactorial_pred {d t : ℕ} (hd : Odd d) (ht : Even t) (hle : d ≤ t) :
    d ∣ (t - 1)‼ := by
  obtain ⟨a, rfl⟩ := hd
  obtain ⟨b, rfl⟩ := ht
  rw [show b + b - 1 = 2 * (b - 1) + 1 by omega, Nat.doubleFactorial_eq_prod_odd]
  cases a with
  | zero => exact one_dvd _
  | succ a =>
    exact Finset.dvd_prod_of_mem (fun i => 2 * (i + 1) + 1)
      (Finset.mem_range.mpr (by omega : a < b - 1))

private lemma dvd_coeff_hermite_of_lt {m k : ℕ} (hm : Odd (m + 1)) (hk : k < m + 1) :
    ((m + 1 : ℕ) : ℤ) ∣ (hermite (m + 1)).coeff k := by
  rw [coeff_hermite]
  split_ifs with he
  · rw [mul_assoc]
    apply dvd_mul_of_dvd_right
    norm_cast
    -- The odd gcd supplies the part of the modulus missing from the binomial coefficient.
    have hd := odd_dvd_doubleFactorial_pred (Odd.of_dvd_nat hm (Nat.gcd_dvd_left _ _))
      ((Nat.even_sub hk.le).mpr (Nat.even_add.mp he)) (Nat.gcd_le_right _ (Nat.sub_pos_of_lt hk))
    refine dvd_trans ?_ (Nat.mul_dvd_mul_right hd _)
    rw [← Nat.gcd_mul_right]
    refine Nat.dvd_gcd (dvd_mul_right ..) ?_
    rw [mul_comm, ← Nat.choose_mul_succ_eq]
    exact dvd_mul_left ..
  · exact dvd_zero _

/-- For an odd integer $m \ge 3$ and a nonnegative integer $n$, every coefficient of
$\mathrm{He}_{n+m}(X) - X^m \mathrm{He}_n(X)$ is divisible by $m$, where $\mathrm{He}_n$
is the probabilists' Hermite polynomial.

Source: [Codruţ Grosu and Corina Grosu, *The irreducibility of some Wronskian Hermite polynomials*
(arXiv v1, §5, Theorem 31 and its proof, p. 18) (not read; unverified)][grosu2021wronskian]. -/
public theorem dvd_coeff_hermite_add_sub_X_pow_mul {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (n : ℕ) :
    ∀ k, (m : ℤ) ∣ (hermite (n + m) - X ^ m * hermite n).coeff k := by
  rw [← C_dvd_iff_dvd_coeff]
  induction n with
  | zero =>
    rw [zero_add, hermite_zero, map_one, mul_one, C_dvd_iff_dvd_coeff]
    intro k
    rw [coeff_sub, coeff_X_pow]
    rcases lt_trichotomy k m with h | rfl | h
    · rw [ite_eq_right h.ne, sub_zero]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      exact dvd_coeff_hermite_of_lt hodd h
    · simp
    · simp [h.ne', coeff_hermite_of_lt h]
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨X * q - derivative q - X ^ (m - 1) * hermite n, ?_⟩
    rw [Nat.succ_add, hermite_succ, hermite_succ, sub_eq_iff_eq_add.mp hq, map_add,
      derivative_C_mul, derivative_mul, derivative_X_pow]
    ring

end Polynomial
