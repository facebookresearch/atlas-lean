/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import MathlibExt.NumberTheory.Recurrences.GibonacciFibonacciFactorIdentity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Binomial sum of signed Fibonacci numbers as an integral

The signed indices allow the two geometric progressions in Binet's formula to be summed by
the binomial theorem. The resulting powers are the endpoints of an affine power integral.
-/

namespace MetaMathlibExt

open Finset
open scoped goldenRatio

private theorem root_sum (z k : ℝ) (hz : z ≠ 0) (n : ℕ) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (k + 1) ^ i * (k - 1) ^ (n - i) *
        z ^ ((n : ℤ) - 2 * i) = ((k + 1) * z⁻¹ + (k - 1) * z) ^ n := by
  rw [add_pow]
  refine sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hex : (n : ℤ) - 2 * i = ((n - i : ℕ) : ℤ) + (-(i : ℤ)) := by omega
  rw [hex, zpow_add₀ hz, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, mul_pow, mul_pow]
  ring

private theorem integral_endpoints (k : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    n * (∫ y in -k..k, (Real.sqrt 5 * y + 1) ^ (n - 1)) =
        ((1 + k * Real.sqrt 5) ^ n - (1 - k * Real.sqrt 5) ^ n) / Real.sqrt 5 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h₅ : Real.sqrt 5 ≠ 0 := by positivity
  simp only [Nat.succ_sub_one]
  rw [intervalIntegral.integral_comp_mul_add (fun y : ℝ => y ^ s) h₅ (1 : ℝ), integral_pow]
  simp only [smul_eq_mul, Nat.cast_succ]
  rw [show Real.sqrt 5 * k + 1 = 1 + k * Real.sqrt 5 by ring,
    show Real.sqrt 5 * -k + 1 = 1 - k * Real.sqrt 5 by ring]
  field_simp [h₅, show (s : ℝ) + 1 ≠ 0 by positivity]

-- The integral is oriented, so the proof does not need the source's lower bound on k.
set_option linter.unusedVariables false in
/-- **Binomial sum of Fibonacci numbers as an integral.** Let $F \colon \mathbb{Z} \to \mathbb{R}$
be a function whose value $F_m$ at every $m \ge 0$ is the $m$-th Fibonacci number (with $F_0 = 0$
and $F_1 = 1$) and which satisfies $F_{m+2} = F_{m+1} + F_m$ for every integer $m$. Then for every
real $k \ge 2$ and every integer $n \ge 1$,
$$\sum_{i=0}^{n} (-1)^{n+1} \binom{n}{i} (k+1)^i (k-1)^{n-i} F_{n-2i}
  = n \int_{-k}^{k} (\sqrt{5}\, y + 1)^{n-1} \, dy.$$

Source: Maribel Diaz Noguera, Rigoberto Flórez, José L. Ramírez, and Martha Romero Rojas,
*Catalan Identities for Generalized Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024),
Article florez11012023, Corollary 5.2 (`fq-2024-florez11012023-cor-5.2`). -/
public theorem fib_binomial_sum_eq_integral (F : ℤ → ℝ) (hF : ∀ m : ℕ, F m = Nat.fib m)
    (hrec : ∀ m : ℤ, F (m + 2) = F (m + 1) + F m) {k : ℝ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ range (n + 1), (-1) ^ (n + 1) * (n.choose i : ℝ) * (k + 1) ^ i * (k - 1) ^ (n - i) *
        F ((n : ℤ) - 2 * i) =
      n * ∫ y in -k..k, (Real.sqrt 5 * y + 1) ^ (n - 1) := by
  have hf (t : ℤ) : F t = (Int.fib t : ℝ) := by
    have h := fib_mul_gibonacci_add_eq_gibonacci F hrec (t - 1) 0
    simp only [sub_add_cancel, zero_add, add_zero] at h
    rw [show F 1 = 1 by simpa using hF 1, show F 0 = 0 by simpa using hF 0] at h
    simpa using h.symm
  let c (i : ℕ) := (n.choose i : ℝ) * (k + 1) ^ i * (k - 1) ^ (n - i)
  have expand : (∑ i ∈ range (n + 1), (-1 : ℝ) ^ (n + 1) * n.choose i * (k + 1) ^ i *
      (k - 1) ^ (n - i) * F ((n : ℤ) - 2 * i)) = (-1 : ℝ) ^ (n+1) / Real.sqrt 5 *
      ((∑ i ∈ range (n+1), c i * φ ^ ((n : ℤ) - 2*i)) -
        ∑ i ∈ range (n+1), c i * ψ ^ ((n : ℤ) - 2*i)) := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hf, Real.coe_intFib_eq]; dsimp only [c]; ring
  rw [expand, integral_endpoints k hn]
  dsimp only [c]
  rw [root_sum _ _ Real.goldenRatio_ne_zero, root_sum _ _ Real.goldenConj_ne_zero,
    Real.inv_goldenRatio, Real.inv_goldenConj]
  have hφ : (k + 1) * -ψ + (k - 1) * φ = -(1 - k * Real.sqrt 5) := by
    rw [← Real.goldenRatio_sub_goldenConj]; linear_combination -Real.goldenRatio_add_goldenConj
  have hψ : (k + 1) * -φ + (k - 1) * ψ = -(1 + k * Real.sqrt 5) := by
    rw [← Real.goldenRatio_sub_goldenConj]; linear_combination -Real.goldenRatio_add_goldenConj
  rw [hφ, hψ, neg_eq_neg_one_mul (1 - _), neg_eq_neg_one_mul (1 + _), mul_pow, mul_pow,
    pow_succ (-1 : ℝ)]
  have hs : ((-1 : ℝ)^n)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
  field_simp
  linear_combination ((1 + k * Real.sqrt 5)^n - (1 - k * Real.sqrt 5)^n) * hs

end MetaMathlibExt
