/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.Numerical.MidpointRule

open Set MetaMathlibExt

namespace MathlibExtTest.Analysis.Numerical.MidpointRule

-- The midpoint rule has the node `(a + b) / 2` and the coefficient `b - a`.
example {a b : ℝ} (hab : a ≤ b) :
    (QuadratureRule.midpoint hab).node 0 = (a + b) / 2 ∧
      (QuadratureRule.midpoint hab).coeff 0 = b - a :=
  ⟨rfl, rfl⟩

-- On `[0, 1]`, the midpoint rule gives `1 / 4` for `x ↦ x ^ 2`, whose integral is `1 / 3`.
example : (QuadratureRule.midpoint zero_le_one).eval (fun x : ℝ => x ^ 2) = 1 / 4 := by
  norm_num [QuadratureRule.midpoint_eval]

-- For `x ↦ x ^ 2` on `[0, 1]` the error formula gives `1 / 24` times the second derivative `2`,
-- which is the error `1 / 3 - 1 / 4 = 1 / 12`.
example : (∫ x in (0 : ℝ)..1, x ^ 2) - (1 - 0) * ((0 + 1) / 2) ^ 2 = 1 / 12 := by
  obtain ⟨ξ, -, hξ⟩ := exists_integral_sub_midpoint_eq (f := fun x : ℝ => x ^ 2) zero_lt_one
    (contDiff_id.pow 2).contDiffOn
  rw [hξ, iteratedDeriv_eq_iterate, iter_deriv_pow]
  norm_num

-- An affine function has second derivative `0`, so the midpoint rule integrates it exactly.
example {a b : ℝ} (hab : a < b) (α β : ℝ) :
    (∫ x in a..b, α * x + β) = (b - a) * (α * ((a + b) / 2) + β) := by
  obtain ⟨ξ, -, hξ⟩ := exists_integral_sub_midpoint_eq (f := fun x : ℝ => α * x + β) hab
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
  have h2 : iteratedDeriv 2 (fun x : ℝ => α * x + β) ξ = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv (fun x : ℝ => α * x + β) = fun _ => α := by
      funext x
      simp
    rw [hd, deriv_const]
  rw [h2, mul_zero, sub_eq_zero] at hξ
  exact hξ

-- The first moment: the midpoint rule integrates `x ↦ x` exactly on `[a, b]`.
example {a b : ℝ} (hab : a < b) :
    (QuadratureRule.midpoint hab.le).eval (fun x => x ^ 1) =
      (QuadratureWeight.one hab).weightedIntegral (fun x => x ^ 1) :=
  (QuadratureRule.exactUpTo_iff_moments _ _).1 (QuadratureRule.midpoint_exactUpTo_one hab) 1
    le_rfl

end MathlibExtTest.Analysis.Numerical.MidpointRule
