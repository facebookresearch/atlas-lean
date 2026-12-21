/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RealJordanForm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Complex
import Mathlib.Tactic.NormNum

/-! Concrete tests for the real Jordan block of a length-two conjugate-pair chain. -/

namespace MathlibExtTest.LinearAlgebra.Matrix.RealJordanForm

open MathlibExt.LinearAlgebra.Matrix.RealJordanForm

-- The diagonal blocks both have the expected signs in off-diagonal entries.
example : realJordanBlock 2 2 3 (0, 0) (0, 1) = -3 := by
  norm_num [realJordanBlock_apply, complexPair]

example : realJordanBlock 2 2 3 (1, 1) (1, 0) = 3 := by
  norm_num [realJordanBlock_apply, complexPair]

-- The superdiagonal block couples matching coordinates only.
example : realJordanBlock 2 2 3 (0, 1) (1, 1) = 1 := by
  norm_num [realJordanBlock_apply, Matrix.one_apply]

example : realJordanBlock 2 2 3 (0, 0) (1, 1) = 0 := by
  norm_num [realJordanBlock_apply, Matrix.one_apply]

example : realJordanBlock 2 2 3 (1, 0) (0, 0) = 0 := by
  norm_num [realJordanBlock_apply]

-- The explicit rotation is Mathlib's matrix for left multiplication by `I`.
example : complexPair 0 1 = Algebra.leftMulMatrix Complex.basisOneI Complex.I := by
  simpa only [complexPair, Complex.I_re, Complex.I_im] using
    (Algebra.leftMulMatrix_complex Complex.I).symm

-- The single real rotation block splits into the two stated complex blocks at `I` and `-I`.
example :
    ∃ P : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ, IsUnit P ∧
      (realJordanBlock 1 0 1).map Complex.ofRealHom * P =
        P * Matrix.blockDiagonal (fun q =>
          MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted.jordanBlock 1
            ((![Complex.I, -Complex.I] : Fin 2 → ℂ) q)) := by
  simpa using realJordanBlock_complex_split 1 0 1

example :
    ∃ (r : ℕ) (size : Fin r → ℕ) (root : Fin r → ℂ), IsComplexForm (complexPair 0 1) size root :=
  exists_complexForm (complexPair 0 1)

end MathlibExtTest.LinearAlgebra.Matrix.RealJordanForm
