/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.CellAgingVariabilityMalthus

open CellAging MeasureTheory Set Real

-- The hazard vanishes at birth without violating the strict derivative inequality there.
example : finiteAgeHazard 0 = 0 ∧ deriv finiteAgeHazard 0 = 2 := by
  have h := (finiteAgeHazard_spec.1 0 (by constructor <;> norm_num)).2.2.1
  simpa [finiteAgeHazard] using h

-- The interior density exceeds one at age 3/4; it is not bounded above by its value at birth.
example : 1 < finiteAgeHazard (3 / 4) * exp (-(∫ x in (0 : ℝ)..3/4, finiteAgeHazard x)) := by
  rw [(finiteAgeHazard_spec.1 (3/4) (by constructor <;> norm_num)).2.2.2.2.1]
  norm_num
