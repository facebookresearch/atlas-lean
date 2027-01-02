/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.AffineInvariantPolynomialSpaces
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Tests for spaces stable under affine substitutions

No finite-dimensional space of continuous functions that contains the exponential function is
stable under the substitutions `x ↦ r + x / 2`: the theorem would make `exp` a polynomial `p`, and
then `p' = p`, which forces `p = 0`.
-/

namespace MathlibExtTest.Analysis.AffineInvariantPolynomialSpaces

open Polynomial

example {V : Submodule ℝ (ℝ → ℝ)} [FiniteDimensional ℝ V] (hcont : ∀ f ∈ V, Continuous f)
    (hV : ∀ f ∈ V, ∀ r : ℝ, (fun x ↦ f (r + 1 / 2 * x)) ∈ V) : Real.exp ∉ V := by
  intro hexp
  obtain ⟨p, -, hp⟩ := (Real.mem_iff_polynomial_of_affine_stable hcont (by norm_num)
    (by rw [abs_of_pos (by norm_num)]; norm_num) hV Real.exp).1 hexp
  have hp0 : p ≠ 0 := by
    rintro rfl
    simpa using congrFun hp 0
  have hd : derivative p = p := by
    refine Polynomial.funext fun x ↦ ?_
    have h1 := congrFun (congrArg deriv hp) x
    rw [Real.deriv_exp, Polynomial.deriv] at h1
    rw [← h1, hp]
  by_cases h0 : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h0, derivative_C] at hd
    exact hp0 (by rw [eq_C_of_natDegree_eq_zero h0, ← hd])
  · have := natDegree_derivative_lt h0
    rw [hd] at this
    exact lt_irrefl _ this

end MathlibExtTest.Analysis.AffineInvariantPolynomialSpaces
