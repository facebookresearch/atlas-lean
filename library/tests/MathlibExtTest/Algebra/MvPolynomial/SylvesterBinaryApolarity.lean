/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.MvPolynomial.SylvesterBinaryApolarity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace SylvesterBinaryApolarityTest
open MvPolynomial
private abbrev P := MvPolynomial (Fin 2) ℂ
private noncomputable abbrev x : P := X 0
private noncomputable abbrev y : P := X 1

-- The prescribed projective directions are (1:0) and (0:1); the latter has no slope v/u.
-- A mixed cubic is not in their power span, since its mixed partial derivative is nonzero.
example : ¬ ∃ a b : ℂ, x ^ 2 * y = C a * x ^ 3 + C b * y ^ 3 := by
  rintro ⟨a, b, e⟩
  let u : Fin 2 → ℂ := ![1, 0]
  let v : Fin 2 → ℂ := ![0, 1]
  have nz (i : Fin 2) : u i ≠ 0 ∨ v i ≠ 0 := by fin_cases i <;> simp [u, v]
  have sep (i j : Fin 2) (ne : i ≠ j) : v i * u j - u i * v j ≠ 0 := by
    fin_cases i <;> fin_cases j <;> simp_all [u, v]
  have form : (x ^ 2 * y).IsHomogeneous 3 :=
    (isHomogeneous_X_pow 0 2).mul (isHomogeneous_X ℂ 1)
  have h := (sylvester_binary_apolarity (by decide : 2 ≤ 3) u v nz sep _ form).mpr
    ⟨![a, b], by simpa [u, v, x, y, Fin.sum_univ_two] using e⟩
  norm_num [List.ofFn_succ, u, v, x, y, pderiv_mul, pderiv_pow, pderiv_X] at h

-- Conversely the mixed annihilator recovers a decomposition in the sloped direction (1:1)
-- and the direction (0:1), even if one of the coefficients happens to vanish.
example (F : P) (hom : F.IsHomogeneous 3) (kill : pderiv 0 (pderiv 0 F - pderiv 1 F) = 0) :
    ∃ a b : ℂ, F = C a * (x + y) ^ 3 + C b * y ^ 3 := by
  let u : Fin 2 → ℂ := ![1, 0]
  let v : Fin 2 → ℂ := ![1, 1]
  have nz (i : Fin 2) : u i ≠ 0 ∨ v i ≠ 0 := by fin_cases i <;> simp [u, v]
  have sep (i j : Fin 2) (ne : i ≠ j) : v i * u j - u i * v j ≠ 0 := by
    fin_cases i <;> fin_cases j <;> simp_all [u, v]
  obtain ⟨c, e⟩ := (sylvester_binary_apolarity (by decide : 2 ≤ 3) u v nz sep F hom).mp
    (by simpa [u, v, List.ofFn_succ] using kill)
  exact ⟨c 0, c 1, by simpa [u, v, Fin.sum_univ_two, x, y] using e⟩

-- Dropping projective distinctness makes the converse false. Repeating the annihilator
-- of x kills x²y, but no sum of powers in the single direction (1:0) gives that monomial.
example : pderiv 1 (pderiv 1 (x ^ 2 * y)) = 0 ∧ ¬ ∃ c : ℂ, x ^ 2 * y = C c * x ^ 3 := by
  constructor
  · norm_num [x, y, pderiv_mul, pderiv_pow, pderiv_X]
  · rintro ⟨c, e⟩; have h := congrArg (pderiv 1) e
    norm_num [x, y, pderiv_mul, pderiv_pow, pderiv_X, pderiv_C_mul] at h

end SylvesterBinaryApolarityTest
