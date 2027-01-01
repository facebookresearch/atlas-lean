/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LinearSubspaces

open Module MathlibExt.NumberTheory.LinearSubspacesWanted.LinearSubspaces
open scoped ENNReal

-- Approximating a plane by lines uses the lines in the approximating space.
example (X : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) (h : finrank ℝ X = 2) :
    3 ≤ diophantineExponent 1 X := by
  have e := (theorem_1 (d := 3) (by decide) 2 (by decide) (by decide) 1 (by decide)
    (by decide)).1 X h
  rw [← ENNReal.natCast_sub, show 3 - 2 = (1 : ℕ) by decide] at e
  simpa using e

-- For equal ranks the distance uses the opposite direction. The sharp exponent
-- for two-dimensional subspaces of three-space is three halves.
example : ∃ X : Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
    finrank ℝ X = 2 ∧ diophantineExponent 2 X = 3 / 2 := by
  have e := (theorem_1 (d := 3) (by decide) 2 (by decide) (by decide) 2 (by decide)
    (by decide)).2
  rw [← ENNReal.natCast_sub, show 3 - 2 = (1 : ℕ) by decide] at e
  simpa using e
