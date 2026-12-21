/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.HeatPolynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open Polynomial
open scoped Polynomial.Bivariate Nat
open MathlibExt.Analysis.PDE.HeatPolynomial
open MathlibExt.Analysis.HeatKernelWanted.Analysis.ODE (heatSolution)

-- The Gaussian integral of `y ↦ y ^ 2` at a positive time `t` is `x ^ 2 + 2 t`, the heat
-- polynomial of `X ^ 2` (the second moment of the Gaussian of variance `2 t`).
example (x t : ℝ) (ht : 0 < t) :
    heatSolution (fun y => (X ^ 2 : ℝ[X]).eval y) t x = x ^ 2 + 2 * t := by
  rw [← ((heatPolynomial_unique_eq_heatSolution (X ^ 2)).2.2 x t ht).2,
    tsum_eq_sum (s := Finset.range 2) fun k hk => ?_]
  · simp [Finset.sum_range_succ]
    ring
  · rw [iterate_derivative_eq_zero, eval_zero, mul_zero]
    simp only [Finset.mem_range, not_lt] at hk
    simp only [natDegree_pow, natDegree_X, mul_one]
    omega

-- The time derivative of `x ^ 3 + 6 x t`.
private theorem deriv_cubic_time (x t : ℝ) :
    deriv (fun s : ℝ => x ^ 3 + 6 * x * s) t = 6 * x := by
  simp

-- The second space derivative of `x ^ 3 + 6 x t`.
private theorem iteratedDeriv_cubic_space (x t : ℝ) :
    iteratedDeriv 2 (fun y : ℝ => y ^ 3 + 6 * y * t) x = 6 * x := by
  have hp : (fun y : ℝ => y ^ 3 + 6 * y * t) = fun y => (X ^ 3 + C (6 * t) * X : ℝ[X]).eval y := by
    funext y
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    ring
  have hd (p : ℝ[X]) : deriv (fun y => p.eval y) = fun y => p.derivative.eval y :=
    funext fun y => p.deriv
  rw [hp, iteratedDeriv_succ, iteratedDeriv_one, hd, hd]
  simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C, derivative_X,
    zero_mul, zero_add, mul_one, eval_add, eval_mul, eval_C, eval_pow, eval_X, map_natCast,
    eval_natCast, Nat.cast_ofNat]
  norm_num
  ring

-- Uniqueness singles out `x ^ 3 + 6 x t` as the heat polynomial of `X ^ 3`: it is a polynomial in
-- `(x, t)`, solves the heat equation everywhere and takes the initial values `x ^ 3`.
example :
    (fun x t : ℝ => ∑' k : ℕ, t ^ k / (k ! : ℝ) * (derivative^[2 * k] (X ^ 3 : ℝ[X])).eval x) =
      fun x t => x ^ 3 + 6 * x * t := by
  refine (((heatPolynomial_unique_eq_heatSolution (X ^ 3)).2.1 _).1
    ⟨⟨C (X ^ 3) + C (C 6 * X) * Y, fun x t => ?_⟩, fun x t => ?_, fun x => ?_⟩).symm
  · simp only [evalEval_add, evalEval_mul, evalEval_C, evalEval_X, eval_pow, eval_X, eval_mul,
      eval_C]
  · rw [deriv_cubic_time, iteratedDeriv_cubic_space]
  · simp

-- Only finitely many even derivatives of a polynomial are nonzero.
example (q : ℝ[X]) : {k : ℕ | derivative^[2 * k] q ≠ 0}.Finite :=
  (heatPolynomial_unique_eq_heatSolution q).1

#print axioms heatPolynomial_unique_eq_heatSolution
