/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.OddPolarPolynomialIterateError
import Mathlib.Tactic.NormNum

/-! Tests for the spectral error on compact singular value decompositions. -/

open Matrix Polynomial Set
open scoped Matrix.Norms.L2Operator

-- At step zero only the compact diagonal contributes, even for a rank-one rectangular matrix.
example (q : Polynomial ℝ) (U : Matrix (Fin 3) (Fin 1) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ‖(U * Vᵀ).polarFactor - (oddPolarPolynomialEval q)^[0] (U * Vᵀ)‖ = 0 := by
  have h := oddPolarPolynomialEval_iterate_error q 0 (U * Vᵀ) U V (fun _ => 1) hU hV
    (by rw [diagonal_one, Matrix.mul_one]) (fun _ => zero_lt_one) (by decide)
  obtain ⟨i, hi⟩ := h.1
  simpa using hi.symm

-- With singular values 1 and 2, two cubic Newton–Schulz steps give signed entries 1 and -1.
-- The second coordinate therefore realizes the spectral error 2, rather than 0.
example (U : Matrix (Fin 3) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    let s := fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2
    let X := U * diagonal s * Vᵀ
    let q := C (3 / 2 : ℝ) + monomial 1 (-1 / 2)
    ‖X.polarFactor - (oddPolarPolynomialEval q)^[2] X‖ = 2 := by
  intro s X q
  have h := oddPolarPolynomialEval_iterate_error q 2 X U V s hU hV rfl
    (fun i => by dsimp [s]; split <;> norm_num) (by decide)
  apply h.unique
  have herr (i : Fin 2) : |1 - (oddPolarScalarEval q)^[2] (s i)| = if i = 0 then 0 else 2 := by
    rw [show oddPolarScalarEval q = polarNewtonSchulzScalar from
      funext oddPolarScalarEval_newtonSchulz]
    by_cases hi : i = 0 <;> norm_num [s, hi, Function.iterate_succ_apply', polarNewtonSchulzScalar]
  refine ⟨⟨1, by simpa using herr 1⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  apply (herr i).le.trans
  split <;> norm_num
