/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA386548
import Mathlib.Tactic.NormNum.Prime

open MathlibExt.NumberTheory.OeisA386548Wanted

example : Int.ModEq 625 (diagonalQuadraticRationalCoefficient 50)
    (diagonalQuadraticRationalCoefficient 10) := by
  simpa using diagonal_quadratic_rational_supercongruence_holds 5 2 2
    (by norm_num) (by decide) (by decide) (by decide)

example : Int.ModEq 49 (diagonalQuadraticRationalCoefficient 21) (-3) := by
  have h : diagonalQuadraticRationalCoefficient 3 = -3 := by decide
  simpa [h] using diagonal_quadratic_rational_supercongruence_holds 7 3 1
    (by norm_num) (by decide) (by decide) (by decide)
