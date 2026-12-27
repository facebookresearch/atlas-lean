/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.HeisenbergExponentEquation

open Matrix.SpecialLinearGroup

private abbrev A := transvection (show (0 : Fin 3) ≠ 1 by decide) (1 : ℤ)
private abbrev B := transvection (show (1 : Fin 3) ≠ 2 by decide) (1 : ℤ)
private abbrev C := transvection (show (0 : Fin 3) ≠ 2 by decide) (1 : ℤ)

-- Repeating a negative exponent gives a positive central exponent.
example : B⁻¹ * A⁻¹ * B * A * C = 1 := by
  simpa using (heisenberg_zpow_eq_one_iff (-1) (-1) 1).mpr rfl

-- In this order the commutator is cancelled by C, not by its inverse.
example : B * A * B⁻¹ * A⁻¹ * C⁻¹ ≠ 1 := by
  simpa using mt (heisenberg_zpow_eq_one_iff 1 1 (-1)).mp (by decide)
