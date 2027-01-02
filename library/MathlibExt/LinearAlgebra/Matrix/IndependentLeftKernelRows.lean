/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Independent equations for the column space of a matrix with a nonsingular row minor -/

@[expose] public section

namespace Matrix

/-- Over any field, let `A` be a finite square matrix with independent rows and `D` a matrix
with the same columns and finitely many rows. The rows of `R = [-D A⁻¹ | 1]` are independent,
and `R` annihilates the vertical concatenation of `A` and `D`. This includes empty blocks.

Sources: Karp, Pérez Millán, Dasgupta, Dickenstein and Gunawardena, “Complex-linear invariants
of biochemical networks”, equations (4)–(6), doi:10.1016/j.jtbi.2012.07.004. -/
theorem independent_leftKernel_rows_of_minor {K U V : Type*} [Field K] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (A : Matrix U U K) (D : Matrix V U K)
    (hA : LinearIndependent K A.row) :
    let R := fromCols (-(D * A⁻¹)) (1 : Matrix V V K)
    LinearIndependent K R.row ∧ R * fromRows A D = 0 := by
  dsimp only
  constructor
  · apply vecMul_injective_iff.mp
    intro x y h
    simpa only [vecMul_fromCols, vecMul_one, Sum.elim_inr] using
      congrArg (fun z : U ⊕ V → K => fun i : V => z (Sum.inr i)) h
  · have h := A.isUnit_iff_isUnit_det.mp (linearIndependent_row_iff_isUnit.mp hA)
    rw [fromCols_mul_fromRows, Matrix.neg_mul, A.nonsing_inv_mul_cancel_right D h, Matrix.one_mul,
      neg_add_cancel]

end Matrix
