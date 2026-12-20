/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.LinearModel.RidgeSmoother
import Mathlib.Tactic.NormNum

/-! # Tests for the ridge smoother and its tuning set -/

open Matrix RidgeRegression

-- For the zero design with a nonempty sample, the score is constant in t.
example (y : Fin 2 → ℝ) : gcvTuning (0 : Matrix (Fin 2) (Fin 1) ℝ) y = Set.Ioi 0 := by
  ext t
  simp [gcvTuning, smoother, isMinOn_iff]

-- Zero tuning fits every column-space vector exactly, not just the zero vector.
example : smoother (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 *ᵥ ![1, -2] = ![1, -2] := by
  simpa using smoother_zero_fit (X := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (by simp) ![1, -2]
