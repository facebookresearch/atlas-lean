/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SparseGenericDeterminant
import Mathlib.Tactic.FinCases

/-! # The full generic two-by-two determinant versus a triangular one -/

open Matrix MvPolynomial MetaMathlibExt.Matrix

example : Irreducible (Matrix.mvPolynomialX (Fin 2) (Fin 2) ℚ).det := by
  apply irreducible_det_of_generic_support (Function.Embedding.refl _)
  · exact fun _ _ ↦ Or.inr rfl
  · simp [Matrix.mvPolynomialX_apply]
  · apply IsSupportIrreducible.of_forall_ne_zero
    simp [Matrix.mvPolynomialX_apply]

example (a b c : MvPolynomial (Fin 3) ℚ) : (!![a, b; 0, c]).det = a * c := by
  simp [Matrix.det_fin_two]
