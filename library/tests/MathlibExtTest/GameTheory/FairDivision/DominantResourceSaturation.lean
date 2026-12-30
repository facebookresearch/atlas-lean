/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.DominantResourceSaturation
import MathlibExtTest.GameTheory.FairDivision.DominantResourceFairness
import Mathlib.Tactic.FinCases

/-!
# Saturation for a user who stays active after the first round
-/

open MathlibExt.GameTheory.FairDivision.Leontief
open MathlibExtTest.GameTheory.FairDivision.DominantResourceFairnessTests

-- Resource 1 fills first, but user 0 needs only resource 0.
example : ∑ j, (drf zeroDemands).share j 0 = 1 := by
  obtain ⟨r, hr, hsum⟩ := drf_exists_saturated_resource zeroDemands 0
  rw [zeroDemands_normalized] at hr
  fin_cases r
  · exact hsum
  · simp at hr
