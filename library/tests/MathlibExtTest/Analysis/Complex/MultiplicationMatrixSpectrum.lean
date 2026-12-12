/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.MultiplicationMatrixSpectrum

open Complex Matrix Polynomial
open scoped ComplexConjugate

-- The action on coordinates and multiplication of matrices use the existing algebra map.
example (z w : ℂ) : Algebra.leftMulMatrix basisOneI z *ᵥ ![w.re, w.im] = ![(z*w).re, (z*w).im] ∧
    Algebra.leftMulMatrix basisOneI z * Algebra.leftMulMatrix basisOneI w =
      Algebra.leftMulMatrix basisOneI (z*w) := by
  exact ⟨Algebra.leftMulMatrix_mulVec_repr basisOneI z w, (map_mul _ z w).symm⟩

-- Both directions on the zero matrix, including uniqueness even when the matrix is singular.
example : ∃! z : ℂ, Algebra.leftMulMatrix basisOneI z = 0 :=
  (commute_quarterTurn_iff_existsUnique_leftMul 0).mp (Commute.zero_left _)

-- Conjugation fixes the real axis but does not commute with the quarter turn.
example : ¬Commute (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)
    (Algebra.leftMulMatrix basisOneI I) := by
  intro h
  obtain ⟨z, hz, _⟩ := (commute_quarterTurn_iff_existsUnique_leftMul _).mp h
  rw [Algebra.leftMulMatrix_complex] at hz
  have h₀ : z.re = 1 := congrArg (fun M ↦ M 0 0) hz
  have h₁ : z.re = -1 := congrArg (fun M ↦ M 1 1) hz
  linarith

example (z : ℂ) : Commute (Algebra.leftMulMatrix basisOneI z) (Algebra.leftMulMatrix basisOneI I) :=
  (commute_quarterTurn_iff_existsUnique_leftMul _).mpr
    ⟨z, rfl, fun _ h ↦ Algebra.leftMulMatrix_injective basisOneI h⟩

-- The quarter turn has both imaginary roots, whereas a real multiplier has a repeated root.
example : spectrum ℂ ((Algebra.leftMulMatrix basisOneI I).map (algebraMap ℝ ℂ)) = {I, -I} := by
  simpa using (charpoly_and_spectrum_complexified_leftMul I).2

example (r : ℝ) : ((Algebra.leftMulMatrix basisOneI (r : ℂ)).map (algebraMap ℝ ℂ)).charpoly =
    (X - C (r : ℂ)) ^ 2 := by
  simpa [pow_two] using (charpoly_and_spectrum_complexified_leftMul (r : ℂ)).1
