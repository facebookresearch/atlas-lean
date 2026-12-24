/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Particles.StandardModel.ColorChannelProjections
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace PhyslibExt.Particles.StandardModel.ColorChannelProjectionsTest

open scoped Matrix

local notation "ColorMatrix" => Matrix (Fin 3) (Fin 3) ℂ

-- A diagonal matrix unit is not entirely in either channel; the normalization is 1/3.
example : colorSingletProjection (Matrix.single 0 0 1 : ColorMatrix) =
    (1 / 3 : ℂ) • (1 : ColorMatrix) := by
  rw [colorSingletProjection_apply, Matrix.trace_single_eq_same]

-- The octet residual has the sign X - P₁ X and retains the nonconstant diagonal.
example : colorOctetProjection (Matrix.single 0 0 1 : ColorMatrix) =
    Matrix.diagonal ![(2 / 3 : ℂ), -1 / 3, -1 / 3] := by
  rw [colorOctetProjection_apply, colorSingletProjection_apply, Matrix.trace_single_eq_same]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.single_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply]

-- An off-diagonal unit lies entirely in the octet, regardless of its complex phase.
example : colorOctetProjection (Matrix.single 0 1 Complex.I : ColorMatrix) =
    Matrix.single 0 1 Complex.I := by
  rw [colorOctetProjection_apply, colorSingletProjection_apply,
    Matrix.trace_single_eq_of_ne 0 1 Complex.I (by decide : (0 : Fin 3) ≠ 1)]
  simp

-- Trace extraction is complex linear rather than conjugate linear.
example : colorSingletProjection (Matrix.single 0 0 Complex.I : ColorMatrix) =
    (Complex.I / 3 : ℂ) • (1 : ColorMatrix) := by
  rw [colorSingletProjection_apply, Matrix.trace_single_eq_same]

end PhyslibExt.Particles.StandardModel.ColorChannelProjectionsTest
