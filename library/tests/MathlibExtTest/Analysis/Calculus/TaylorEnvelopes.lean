/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.TaylorEnvelopes
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Polynomial Set RealAnalysis

-- At order zero, even |x| at 0 is covered; the witnesses must be nonzero constants.
example : ∃ P Q : ℝ[X], P.degree = 0 ∧ Q.degree = 0 ∧ Q - P = C (1 / 10) ∧
    ∃ ε > 0, ∀ x ∈ Icc 0 ε, P.eval x ≤ |x| ∧ |x| ≤ Q.eval x := by
  have h : ContDiff ℝ (0 : ℕ) (fun x : ℝ => |x|) := by simpa using continuous_abs
  simpa using exists_polynomial_envelopes_of_contDiff h 0 (show 0 < (1 / 10 : ℝ) by norm_num)

-- At odd order the same envelopes cannot also bound the function just to the left.
example : ∃ P Q : ℝ[X], P.degree = 3 ∧ Q.degree = 3 ∧
    (∃ ε > 0, ∀ x ∈ Icc 2 (2 + ε), P.eval x ≤ Real.exp x ∧ Real.exp x ≤ Q.eval x) ∧
    (∀ y < 2, Q.eval y < P.eval y) := by
  obtain ⟨P, Q, hP, hQ, gap, right⟩ := exists_polynomial_envelopes_of_contDiff
    (n := 3) Real.contDiff_exp 2 (show 0 < (1 / 1000 : ℝ) by norm_num)
  refine ⟨P, Q, by simpa using hP, by simpa using hQ, right, fun y hy => ?_⟩
  have hid := congrArg (Polynomial.eval y) gap
  simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow] at hid
  have hcube : (y - 2) ^ 3 < 0 := (show Odd 3 by decide).pow_neg (sub_neg.mpr hy)
  linarith
