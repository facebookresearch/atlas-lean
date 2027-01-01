/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.MatrixExponentPower
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! Tests for `MathlibExt.Analysis.Complex.MatrixExponentPower`.

* The slit plane, where the power is defined, is the complement of the nonpositive real axis, and
  the imaginary part of the principal logarithm lies strictly between `-π` and `π` there.
* `z ^ 0 = 1`, and `z ^ M` with the identity matrix `M = 1` is `z • 1`.
* For a diagonal matrix `M = diagonal d`, `z ^ M = diagonal (fun i => z ^ d i)` with the principal
  complex power. -/

open Complex Matrix MathlibExt.Analysis.Complex.MatrixExponentPower

namespace MathlibExtTest.Analysis.Complex.MatrixExponentPower

-- The slit plane is the complement of the nonpositive real axis.
example (z : ℂ) : z ∈ slitPlane ↔ ¬ (z.im = 0 ∧ z.re ≤ 0) := by
  rw [mem_slitPlane_iff, not_and_or, not_le]
  tauto

-- On the slit plane the imaginary part of the principal logarithm lies in `(-π, π)`.
example (z : slitPlane) : -Real.pi < (log (z : ℂ)).im ∧ (log (z : ℂ)).im < Real.pi := by
  rw [log_im]
  refine ⟨neg_pi_lt_arg _, arg_lt_pi_iff.2 ?_⟩
  rcases mem_slitPlane_iff.1 z.2 with h | h
  · exact Or.inl h.le
  · exact Or.inr h

-- `z ^ 0 = 1`.
example (n : ℕ) (z : slitPlane) : matrixCpow (0 : Matrix (Fin n) (Fin n) ℂ) z = 1 := by
  simp [matrixCpow, NormedSpace.exp_zero]

-- A diagonal exponent gives the diagonal of principal complex powers.
example (n : ℕ) (d : Fin n → ℂ) (z : slitPlane) :
    matrixCpow (diagonal d) z = diagonal (fun i => (z : ℂ) ^ d i) := by
  have hz : (z : ℂ) ≠ 0 := slitPlane_ne_zero z.2
  rw [matrixCpow, ← diagonal_smul, exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, ← exp_eq_exp_ℂ, cpow_def_of_ne_zero hz, mul_comm]

-- The identity exponent: `z ^ 1 = z • 1`.
example (n : ℕ) (z : slitPlane) : matrixCpow (1 : Matrix (Fin n) (Fin n) ℂ) z = (z : ℂ) • 1 := by
  have hz : (z : ℂ) ≠ 0 := slitPlane_ne_zero z.2
  rw [matrixCpow, smul_one_eq_diagonal, smul_one_eq_diagonal, exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← exp_eq_exp_ℂ, exp_log hz]

end MathlibExtTest.Analysis.Complex.MatrixExponentPower
