/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.PopulationDynamics.FemaleHarvestingMaleStocking
import Mathlib.Tactic.NormNum

/-!
# Tests for the FHMS mating models

Evaluations of the two vector fields, their Jacobian matrices and the critical harvesting rate of
`Domains.Biology.PopulationDynamics.FemaleHarvestingMaleStocking` at explicit states and
parameters.
-/

namespace DomainsTest.Biology.PopulationDynamics.FemaleHarvestingMaleStocking

open Domains.Biology.PopulationDynamics.FemaleHarvestingMaleStocking

-- Away from equilibrium: the FHMS vector field at `(f, m) = (1/2, 1/4)` for
-- `(r, α, h, s) = (1/2, 8, 0, 0)`.
example : field (1 / 2) 8 0 0 (1 / 2, 1 / 4) = (-3 / 8, -1 / 8) := by
  norm_num [field]

-- `(1/4, 1/4)` is an equilibrium of the FHMS model for `(r, α, h, s) = (1/2, 16, 0, 0)`, where the
-- Jacobian matrix has negative diagonal entries.
example : field (1 / 2) 16 0 0 (1 / 4, 1 / 4) = 0 := by
  norm_num [field]

example : jacobian (1 / 2) 16 0 0 (1 / 4, 1 / 4) = !![-1 / 2, 1 / 2; 1 / 2, -1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jacobian]

-- The weak-Allee vector field differs from the FHMS one, for example at `(1/2, 1/4)` for
-- `(r, α, h, s) = (1/2, 8, 0, 0)`.
example : alleeField (1 / 2) 8 0 0 (1 / 2, 1 / 4) = (-7 / 16, -3 / 16) := by
  norm_num [alleeField]

-- The Turing witness: `(1/6, 3/5)` is an equilibrium of the weak-Allee model for
-- `(r, α, h, s) = (1/2, 1200/7, 1, 4/9)`, with a positive diagonal entry `J₁₁ = 4/7`.
example : alleeField (1 / 2) (1200 / 7) 1 (4 / 9) (1 / 6, 3 / 5) = 0 := by
  norm_num [alleeField]

example : alleeJacobian (1 / 2) (1200 / 7) 1 (4 / 9) (1 / 6, 3 / 5) =
    !![4 / 7, -55 / 63; 18 / 7, -10 / 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [alleeJacobian]

-- The critical harvesting rate for `(r, α, s) = (1/2, 54, 0)` is `0`, and for these parameters
-- with `h = 0` the double equilibrium `(1/3, 1/3)` has a singular Jacobian matrix.
example : criticalHarvest (1 / 2) 54 0 = 0 := by
  have h : Real.sqrt (4 * 54 * (1 - 1 / 2) * (1 - 0) / 27) = 2 := by
    rw [show (4 * 54 * (1 - 1 / 2) * (1 - 0) / 27 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [criticalHarvest, h]
  norm_num

example : alleeField (1 / 2) 54 0 0 (1 / 3, 1 / 3) = 0 := by
  norm_num [alleeField]

example : (alleeJacobian (1 / 2) 54 0 0 (1 / 3, 1 / 3)).det = 0 := by
  norm_num [alleeJacobian, Matrix.det_fin_two]

-- At the extinction state both Jacobian matrices are `diag(-(1 + h), s - 1)`.
example : jacobian (1 / 3) 5 2 (1 / 2) 0 = !![-3, 0; 0, -1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jacobian]

example : alleeJacobian (1 / 3) 5 2 (1 / 2) 0 = !![-3, 0; 0, -1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [alleeJacobian]

end DomainsTest.Biology.PopulationDynamics.FemaleHarvestingMaleStocking
