/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ComplexSpectrallyArbitraryPattern
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the complex spectrally arbitrary CFV patterns -/

open Matrix Polynomial

namespace CFVStarTest

-- At the left endpoint, this concrete realization has nilpotency index three rather than four.
private def B : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-1, -1, 0, 0; 0, 0, -1, -1; 1, 1, 0, 0; 0, 0, 1, 1]

example : (∀ i j, B i j ≠ 0 ↔ cfvStarSupport 4 2 i j) ∧ B ^ 3 = 0 ∧ B ^ 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [B, cfvStarSupport]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
  · intro he
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 0 0) he
    norm_num [B, pow_two, Matrix.mul_apply, Fin.sum_univ_four] at h

-- The same support also realizes arbitrary monic quartics, including nonsingular targets.
example (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 4) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℂ, A.charpoly = p ∧ A 1 2 ≠ 0 ∧ A 0 2 = 0 := by
  obtain ⟨A, hA, hchar⟩ := exists_charpoly_cfvStarSupport 4 2 (by norm_num) (by norm_num)
    (by norm_num) p hp hd
  refine ⟨A, hchar, (hA 1 2).mpr (by norm_num [cfvStarSupport]), ?_⟩
  by_contra h
  exact (by norm_num [cfvStarSupport] : ¬ cfvStarSupport 4 2 0 2) ((hA 0 2).mp h)

-- At the opposite endpoint the second row has just one nonzero entry. The chosen target has
-- a repeated nonreal root and does not have real coefficients.
example : ∃ A : Matrix (Fin 4) (Fin 4) ℂ, A 0 2 ≠ 0 ∧ A 1 2 = 0 ∧ A 1 3 ≠ 0 ∧
    A.charpoly = (X - C Complex.I) ^ 4 := by
  obtain ⟨A, hA, hp⟩ := exists_charpoly_cfvStarSupport 4 3 (by norm_num) (by norm_num)
    (by norm_num) _ ((monic_X_sub_C Complex.I).pow 4) (by simp)
  refine ⟨A, (hA 0 2).mpr (by norm_num [cfvStarSupport]), ?_,
    (hA 1 3).mpr (by norm_num [cfvStarSupport]), hp⟩
  by_contra h
  exact (by norm_num [cfvStarSupport] : ¬ cfvStarSupport 4 3 1 2) ((hA 1 2).mp h)

-- An interior cut retains the extra entry at (2,0), the lower chain and the terminal loop,
-- but not the reverse chain. These statements concern the very same witness for any target.
example (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 7) :
    ∃ A : Matrix (Fin 7) (Fin 7) ℂ, A 2 0 ≠ 0 ∧ A 5 4 ≠ 0 ∧ A 6 6 ≠ 0 ∧ A 4 5 = 0 ∧
      A.charpoly = p := by
  obtain ⟨A, hA, hchar⟩ := exists_charpoly_cfvStarSupport 7 4 (by norm_num) (by norm_num)
    (by norm_num) p hp hd
  refine ⟨A, (hA 2 0).mpr (by norm_num [cfvStarSupport]),
    (hA 5 4).mpr (by norm_num [cfvStarSupport]), (hA 6 6).mpr (by norm_num [cfvStarSupport]),
    ?_, hchar⟩
  by_contra h
  exact (by norm_num [cfvStarSupport] : ¬ cfvStarSupport 7 4 4 5) ((hA 4 5).mp h)

end CFVStarTest
