/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Splitting
public import MathlibExt.Analysis.Numerical.SplittingIteration
public import Mathlib.Dynamics.FixedPoints.Defs

/-!
# Stationary splitting iteration

A decomposition `A = M - N` with `M` nonsingular turns the equation `A x = b` into an
affine iteration. Only `M`, not `A`, must be invertible. The bundled sweep is
`Matrix.splittingStep` for the splitting's two matrices, so the fixed-point and limit results
of `MathlibExt.Analysis.Numerical.SplittingIteration` apply to it with `s.sub_eq.symm` and
`s.isUnit_left_det`: `Matrix.splittingStep_eq_self_iff`,
`Matrix.splittingStep_eq_self_iff_preconditioned` and
`Matrix.mulVec_eq_of_tendsto_splittingStep`. A convergent orbit solves the system;
convergence itself is a separate question.

## References

* J. Demmel, *Math 221: Applied Numerical Linear Algebra*, Berkeley, Fall 2024,
  [Lecture 12, Splitting Methods](https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt).
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., §§4.1.2, 4.2.
-/

@[expose] public section

open scoped Matrix
open Function

namespace Matrix.Splitting

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {A : Matrix ι ι K} (s : Splitting A)

/-- One stationary splitting iteration for `A x = b`: send `x` to `M⁻¹ N x + M⁻¹ b`, the step
`Matrix.splittingStep` of the splitting's two matrices. Starting from any vector, repeatedly
applying this map gives the splitting iterates. -/
noncomputable def step (b x : ι → K) : ι → K := splittingStep s.left s.right b x

/-- The updated vector is obtained by solving `M y = N x + b`. -/
theorem left_mulVec_step (b x : ι → K) : s.left *ᵥ s.step b x = s.right *ᵥ x + b :=
  (splittingStep_eq_iff_mulVec_eq s.isUnit_left_det).mp rfl

/-- The fixed-point test is equivalently the vanishing of the residual `b - A x`. -/
theorem isFixedPt_iff_residual_eq_zero (b x : ι → K) :
    IsFixedPt (s.step b) x ↔ b - A *ᵥ x = 0 := by
  change splittingStep s.left s.right b x = x ↔ _
  rw [splittingStep_eq_self_iff s.sub_eq.symm s.isUnit_left_det, sub_eq_zero, eq_comm]

/-- A sweep adds the preconditioned residual to the old vector. -/
theorem step_eq_add_residual (b x : ι → K) : s.step b x = x + s.left⁻¹ *ᵥ (b - A *ᵥ x) := by
  rw [step, splittingStep, splitting_iterationMatrix_eq s.sub_eq.symm s.isUnit_left_det,
    sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec]
  abel

end Matrix.Splitting
