/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.Numerical.SimpsonRule

open Set MetaMathlibExt

namespace MathlibExtTest.Analysis.Numerical.SimpsonRule

-- Simpson's rule has the nodes `a`, `(a + b) / 2` and `b` with the coefficients
-- `(b - a) / 6`, `4 (b - a) / 6` and `(b - a) / 6`.
example {a b : ℝ} (hab : a ≤ b) :
    (QuadratureRule.simpson hab).node 1 = (a + b) / 2 ∧
      (QuadratureRule.simpson hab).coeff 1 = 4 * (b - a) / 6 ∧
      (QuadratureRule.simpson hab).node 2 = b ∧
      (QuadratureRule.simpson hab).coeff 2 = (b - a) / 6 :=
  ⟨rfl, rfl, rfl, rfl⟩

-- On `[0, 1]`, Simpson's rule gives `5 / 24` for `x ↦ x ^ 4`, whose integral is `1 / 5`.
example : (QuadratureRule.simpson zero_le_one).eval (fun x : ℝ => x ^ 4) = 5 / 24 := by
  norm_num [QuadratureRule.simpson_eval]

-- For `x ↦ x ^ 4` on `[0, 1]` the error formula gives `-(1 / 90) (1 / 2) ^ 5` times the fourth
-- derivative `24`, which is the error `1 / 5 - 5 / 24 = -1 / 120`.
example : (∫ x in (0 : ℝ)..1, x ^ 4) -
    (1 - 0) / 6 * (0 ^ 4 + 4 * ((0 + 1) / 2) ^ 4 + 1 ^ 4) = -1 / 120 := by
  obtain ⟨ξ, -, hξ⟩ := exists_integral_sub_simpson_eq (f := fun x : ℝ => x ^ 4) zero_lt_one
    (contDiff_id.pow 4).contDiffOn
  rw [hξ, iteratedDeriv_eq_iterate, iter_deriv_pow]
  norm_num

-- A cubic has fourth derivative `0`, so Simpson's rule integrates `x ↦ x ^ 3` exactly.
example {a b : ℝ} (hab : a < b) :
    (∫ x in a..b, x ^ 3) = (b - a) / 6 * (a ^ 3 + 4 * ((a + b) / 2) ^ 3 + b ^ 3) := by
  obtain ⟨ξ, -, hξ⟩ := exists_integral_sub_simpson_eq (f := fun x : ℝ => x ^ 3) hab
    (contDiff_id.pow 3).contDiffOn
  rw [iteratedDeriv_eq_iterate, iter_deriv_pow, integral_pow] at hξ
  rw [integral_pow]
  norm_num [Nat.descFactorial] at hξ
  linear_combination hξ

-- The third moment: Simpson's rule integrates `x ↦ x ^ 3` exactly on `[a, b]`.
example {a b : ℝ} (hab : a < b) :
    (QuadratureRule.simpson hab.le).eval (fun x => x ^ 3) =
      (QuadratureWeight.one hab).weightedIntegral (fun x => x ^ 3) :=
  (QuadratureRule.exactUpTo_iff_moments _ _).1 (QuadratureRule.simpson_exactUpTo_three hab) 3
    le_rfl

end MathlibExtTest.Analysis.Numerical.SimpsonRule
