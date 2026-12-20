/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RouthHurwitzFinThree
import Mathlib.Tactic.NormNum

/-!
# Tests for the Routh–Hurwitz test for real `3 × 3` matrices

* The diagonal matrix with entries `-1, -2, -3` has characteristic polynomial
  `λ³ + 6 λ² + 11 λ + 6` (written `λ³ - (-6) λ² + 11 λ - (-6)`) and is Hurwitz.
* The companion matrix of `λ³ + λ² + λ + 1 = (λ + 1)(λ² + 1)`, with eigenvalues `-1` and `±i`, has
  `Ψ₁ Ψ₂ = Ψ₃` and is not Hurwitz.
-/

namespace MathlibExtTest.LinearAlgebra.Matrix.RouthHurwitzFinThree

open _root_.Matrix Polynomial

example : (!![-1, 0, 0; 0, -2, 0; 0, 0, -3] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
    X ^ 3 - C (-6) * X ^ 2 + C 11 * X - C (-6) := by
  rw [charpoly_fin_three]
  norm_num [trace_fin_three, det_fin_three]

example : (!![-1, 0, 0; 0, -2, 0; 0, 0, -3] : Matrix (Fin 3) (Fin 3) ℝ).IsHurwitz := by
  obtain ⟨h2, h1, h0⟩ := charpoly_coeff_fin_three (!![-1, 0, 0; 0, -2, 0; 0, 0, -3] :
    Matrix (Fin 3) (Fin 3) ℝ)
  rw [isHurwitz_iff_charpoly_coeff_fin_three, h2, h1, h0]
  norm_num [trace_fin_three, det_fin_three]

example : ¬ (!![0, 1, 0; 0, 0, 1; -1, -1, -1] : Matrix (Fin 3) (Fin 3) ℝ).IsHurwitz := by
  obtain ⟨h2, h1, h0⟩ := charpoly_coeff_fin_three (!![0, 1, 0; 0, 0, 1; -1, -1, -1] :
    Matrix (Fin 3) (Fin 3) ℝ)
  rw [isHurwitz_iff_charpoly_coeff_fin_three, h2, h1, h0]
  norm_num [trace_fin_three, det_fin_three]

end MathlibExtTest.LinearAlgebra.Matrix.RouthHurwitzFinThree
