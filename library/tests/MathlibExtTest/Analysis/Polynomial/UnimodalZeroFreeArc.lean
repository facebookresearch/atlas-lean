/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.UnimodalZeroFreeArc
import Mathlib.Tactic

namespace UnimodalZeroFreeArcTest
open Polynomial Polynomial.UnimodalArc MathlibExt.Combinatorics.Sequences.Unimodal
open Complex Real Finset
open scoped Polynomial

-- An asymmetric profile with two different layer midpoints: the arc is zero-free including both
-- endpoints because the coefficient sequence 0,2,3,2,1 is not constant.
private noncomputable def peak : ℝ[X] := C 2 * X + C 3 * X ^ 2 + C 2 * X ^ 3 + X ^ 4

private lemma peak_degree : peak.natDegree < 5 := by
  unfold peak; compute_degree; decide

private lemma peak_coeff (i : ℕ) : peak.coeff i =
    (if i = 1 then 2 else 0) + (if i = 2 then 3 else 0) +
    (if i = 3 then 2 else 0) + (if i = 4 then 1 else 0) := by
  simp [peak, coeff_C_mul, coeff_X, coeff_X_pow, eq_comm]

private lemma peak_unimodal : IsUnimodal peak.coeff (5 - 1) := by
  refine ⟨2, by decide, ?_, ?_⟩
  · intro i hi; interval_cases i <;> norm_num [peak_coeff]
  · intro i lo hi; norm_num at hi; interval_cases i <;> norm_num [peak_coeff]

example {θ : ℝ} (bound : |θ| ≤ 2 * π / 5) :
    peak.eval₂ ofRealHom (Complex.exp (θ * I)) ≠ 0 := by
  have non : peak ≠ 0 := by intro h; have eq := peak_coeff 2; rw [h] at eq; norm_num at eq
  have pos (i : ℕ) (_ : i < 5) : 0 ≤ peak.coeff i := by rw [peak_coeff]; positivity
  rcases bound.lt_or_eq with lt|eq
  · exact eval_ne_zero_of_abs_lt (n := 5) (by decide) peak_degree non pos peak_unimodal lt
  · intro h; obtain ⟨c, cp, form⟩ :=
      (eval_eq_zero_at_endpoint_iff (n := 5) (by decide) peak_degree non pos peak_unimodal eq).mp h
    have atZero := congrArg (fun P : ℝ[X] ↦ P.coeff 0) form
    simp [peak_coeff, coeff_X_pow] at atZero; linarith

-- This nonmonic geometric polynomial attains both boundaries; for n=5 they are distinct.
private noncomputable def flat : ℝ[X] := C 3 * ∑ i ∈ range 5, X ^ i

example {θ : ℝ} (edge : |θ| = 2 * π / 5) : flat.eval₂ ofRealHom (Complex.exp (θ * I)) = 0 := by
  have cf (i : ℕ) : flat.coeff i = if i < 5 then 3 else 0 := by
    simp [flat, coeff_C_mul, coeff_X_pow]
  have bound : flat.natDegree < 5 := Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr
    (fun i (hi : 4 < i) ↦ by rw [cf, ite_eq_right (by omega)]))
  have non : flat ≠ 0 := by intro h; have val := cf 0; rw [h] at val; norm_num at val
  apply (eval_eq_zero_at_endpoint_iff (n := 5) (by decide) bound non ?_ ?_ edge).mpr ⟨3,
    by norm_num, rfl⟩
  · intro i hi; simp [cf, hi]
  · refine ⟨0, by decide, by simp, ?_⟩; intro i _ h
    rw [cf, cf, ite_eq_left (by omega), ite_eq_left (by omega)]

-- Nonnegativity alone does not force the endpoint equality case: 1+X³ vanishes at exp(2πi/6).
example : ((1 + X ^ 3 : ℝ[X]).eval₂ ofRealHom (Complex.exp (((2 * π / 6 : ℝ) : ℂ) * I))) = 0 := by
  simp only [eval₂_add, eval₂_one, eval₂_pow, eval₂_X, ← Complex.exp_nat_mul]
  push_cast
  rw [show (3 : ℂ) * ((2 * (π : ℂ) / 6) * I) = (π : ℂ) * I by ring, exp_pi_mul_I]; ring

end UnimodalZeroFreeArcTest
