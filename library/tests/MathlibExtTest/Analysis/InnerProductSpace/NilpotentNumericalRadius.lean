/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.NilpotentNumericalRadius
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.NormNum

open Real
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted (jordanBlock)
open MathlibExt.Analysis.InnerProductSpace.NumericalRadius

namespace MathlibExtTest.Analysis.InnerProductSpace.NilpotentNumericalRadius

-- The exponent is the power known to vanish, not the dimension of the space.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (T : H →L[ℂ] H) (hT : T ^ 2 = 0) (hc : ‖T‖ ≤ 1) : numericalRadius T ≤ 1 / 2 := by
  let _ := FiniteDimensional.completeSpace ℂ H
  have h := numericalRadius_le_cos_of_pow_eq_zero T (by decide : 2 ≤ 2) hT hc
  norm_num [Real.cos_pi_div_three] at h ⊢; exact h

-- The two-dimensional shift attains the bound. Thus any proposed universal upper bound for
-- square-zero contractions on this space has to be at least one half.
example (c : ℝ) (hc : ∀ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
    T ^ 2 = 0 → ‖T‖ ≤ 1 → numericalRadius T ≤ c) : 1 / 2 ≤ c := by
  obtain ⟨hp, hn, hv⟩ := numericalRadius_jordanBlock_zero 2 (by decide)
  have h := hc _ hp hn
  rw [hv] at h; norm_num [Real.cos_pi_div_three] at h ⊢; exact h

-- At order three the best bound is strictly larger: the actual 3-by-3 shift has radius √2/2.
example : numericalRadius (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 3)
    (jordanBlock 3 (0 : ℂ))) = Real.sqrt 2 / 2 := by
  have h := (numericalRadius_jordanBlock_zero 3 (by decide)).2.2
  norm_num [Real.cos_pi_div_four] at h ⊢; exact h

end MathlibExtTest.Analysis.InnerProductSpace.NilpotentNumericalRadius
