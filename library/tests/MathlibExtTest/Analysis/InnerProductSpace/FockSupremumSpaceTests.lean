/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.FockSupremumSpace
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith

/-!
# Tests for the Gaussian supremum norm

The entire function `exp (z²)` has norm one for parameter two and is excluded for parameter
one. A kernel centered at `i` tests the comparison with the coefficient model.
-/

namespace MathlibExtTest.Analysis.InnerProductSpace.FockSupremumSpaceTests

open MathlibExt.Analysis.InnerProductSpace.FockSpace

private theorem weighted_exp_sq_le (z : ℂ) :
    Real.exp (-(2 : ℝ) * ‖z‖ ^ 2 / 2) * ‖Complex.exp (z ^ 2)‖ ≤ 1 := by
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_one_iff]
  have h := Complex.re_le_norm (z ^ 2)
  rw [norm_pow] at h
  linarith

private theorem exp_sq_mem :
    (fun z : ℂ => Complex.exp (z ^ 2)) ∈ gaussianSupremumSpace ⟨2, two_pos⟩ := by
  rw [mem_gaussianSupremumSpace_iff]
  refine ⟨(differentiable_id.pow 2).cexp, 1, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact weighted_exp_sq_le z

/-- At parameter two, the weighted absolute value of `exp (z²)` reaches one at zero. -/
example : gaussianSupNorm (α := ⟨2, two_pos⟩) ⟨_, exp_sq_mem⟩ = 1 := by
  apply le_antisymm
  · rw [gaussianSupNorm_eq_ciSup]
    exact ciSup_le weighted_exp_sq_le
  · simpa using norm_apply_le_gaussianSupNorm (α := ⟨2, two_pos⟩) ⟨_, exp_sq_mem⟩ 0

/-- At parameter one, `exp (z²)` grows too fast along the real axis. -/
example : (fun z : ℂ => Complex.exp (z ^ 2)) ∉ gaussianSupremumSpace ⟨1, one_pos⟩ := by
  rw [mem_gaussianSupremumSpace_iff]
  rintro ⟨_, M, hM⟩
  have h : Real.exp (-(1 : ℝ) * ‖(M : ℂ)‖ ^ 2 / 2) * ‖Complex.exp ((M : ℂ) ^ 2)‖ ≤ M :=
    hM ⟨(M : ℂ), rfl⟩
  rw [Complex.norm_exp, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, ← Real.exp_add] at h
  linarith [Real.add_one_le_exp (-1 * M ^ 2 / 2 + M ^ 2), sq_nonneg (M - 1)]

/-- The kernel at `i` has Gaussian supremum norm `exp (1/2)` for parameter one. -/
example : gaussianSupNorm (α := ⟨1, one_pos⟩) ⟨_, fockKernel_mem_gaussianSupremumSpace Complex.I⟩ =
    Real.exp (1 / 2) := by
  rw [gaussianSupNorm_fockKernel, norm_fockKernel]
  simp

end MathlibExtTest.Analysis.InnerProductSpace.FockSupremumSpaceTests
