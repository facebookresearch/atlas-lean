/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Order.Bounds.Basic

/-!
# Trace-norm duality

## i. Overview

This module proves trace-norm duality for complex matrices with attainment:
the trace norm of a matrix is the greatest value of the norm of the trace
against a unitary, and the maximum is attained. The upper bound holds for
every unitary, and the trace norm of a diagonal matrix is the sum of the
norms of its diagonal entries.

The proofs build on the provider real-part form
`Matrix.traceNorm_eq_max_re_tr_U` and the supplied provider definition of
`Matrix.traceNorm`, which are not reproved here.

## ii. Key results

* `traceNorm_eq_max_norm_tr_U`: trace-norm duality with attainment.
* `exists_unitary_norm_tr_eq_traceNorm`: attainment for trace-norm duality.
* `norm_tr_unitary_conjTranspose_mul_le_traceNorm`: the upper bound for
  trace-norm duality.
* `traceNorm_diagonal`: the trace norm of a diagonal matrix is the sum of
  the norms of its diagonal entries.

## iii. Table of contents

* §A: trace-norm duality with attainment.
* §B: attainment for trace-norm duality.
* §C: the upper bound for trace-norm duality.
* §D: the trace norm of a diagonal matrix.

## iv. References

* John Watrous, The Theory of Quantum Information, Eqs. (1.181)-(1.182).
-/

@[expose] public section

namespace PhyslibExt.QuantumInfo.TraceNormDuality

/-! ## A Trace-norm duality with attainment -/

/-- Trace-norm duality with attainment (Watrous, Eq. (1.182)).
Derived from the provider real-part form `Matrix.traceNorm_eq_max_re_tr_U`,
which is not reproved here. -/
theorem traceNorm_eq_max_norm_tr_U {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    IsGreatest {x : ℝ | ∃ U : Matrix.unitaryGroup n ℂ,
      ‖((U : Matrix n n ℂ).conjTranspose * A).trace‖ = x} A.traceNorm := by
  -- Physlib's isometry and duality results use the classical decidable equality.
  classical
  obtain rfl : ‹DecidableEq n› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  have bound (U : Matrix.unitaryGroup n ℂ) :
      ‖((U : Matrix n n ℂ).conjTranspose * A).trace‖ ≤ A.traceNorm :=
    (Matrix.abs_trace_le_traceNorm _).trans_eq
      (Matrix.traceNorm_isometry_left ((Matrix.mem_unitaryGroup_iff_isometry _).mp U.2).2)
  refine ⟨?_, by rintro _ ⟨U, rfl⟩; exact bound U⟩
  obtain ⟨U, hU⟩ := (Matrix.traceNorm_eq_max_re_tr_U A).1
  refine ⟨star U, (bound _).antisymm ?_⟩
  rw [← hU, Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact Complex.re_le_norm _

/-! ## B Attainment for trace-norm duality -/

/-- Attainment for trace-norm duality (Watrous, Eq. (1.182)).
Derived from the provider real-part form `Matrix.traceNorm_eq_max_re_tr_U`,
which is not reproved here. -/
theorem exists_unitary_norm_tr_eq_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    ∃ U : Matrix.unitaryGroup n ℂ,
      ‖((U : Matrix n n ℂ).conjTranspose * A).trace‖ = A.traceNorm := by
  obtain ⟨U, hU⟩ := (traceNorm_eq_max_norm_tr_U A).1
  exact ⟨U, hU⟩

/-! ## C The upper bound for trace-norm duality -/

/-- Upper bound for trace-norm duality (Watrous, Eq. (1.182)).
Derived from the provider real-part form `Matrix.traceNorm_eq_max_re_tr_U`,
which is not reproved here. -/
theorem norm_tr_unitary_conjTranspose_mul_le_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    ‖((U : Matrix n n ℂ).conjTranspose * A).trace‖ ≤ A.traceNorm := by
  exact (traceNorm_eq_max_norm_tr_U A).2 ⟨U, rfl⟩

/-! ## D The trace norm of a diagonal matrix -/

/-- Diagonal trace norm is the sum of entry norms (Watrous, Eq. (1.181)).
Computed from the supplied provider definition of `Matrix.traceNorm`;
the provider duality statement is not reproved here. -/
theorem traceNorm_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    (Matrix.diagonal d).traceNorm = ∑ i, ‖d i‖ := by
  open ComplexOrder in
  have h := (Matrix.PosSemidef.diagonal (d := fun i => (‖d i‖ : ℂ))
    fun i => by simp).traceNorm_eq_trace
  apply Complex.ofReal_injective
  simpa [Matrix.traceNorm, Complex.conj_mul', ← pow_two] using h

end PhyslibExt.QuantumInfo.TraceNormDuality
