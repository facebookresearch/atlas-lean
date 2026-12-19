/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MetricFacilityLocationModel
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic

/-!
# Tests for facility location with Borel lotteries

* A constant mechanism is strategyproof and strongly group strategyproof.
* With one agent, the mechanism that places the facility at the report is a factor-`0`
  approximation of both the social cost and the maximum cost.
-/

namespace MathlibExtTest.GameTheory.MetricFacilityLocationModel

open MeasureTheory MathlibExt.GameTheory.MetricFacilityLocationWanted

-- A constant mechanism is strategyproof.
example (μ : ProbabilityMeasure ℝ) : (facilityLocationModel (Fin 2) ℝ).1.1 (fun _ => μ) :=
  ((facilityLocationModel (Fin 2) ℝ).1.2 _).mpr fun _ _ _ => le_rfl

-- A constant mechanism is strongly group strategyproof: no coalition member can strictly gain.
example (μ : ProbabilityMeasure ℝ) : (facilityLocationModel (Fin 2) ℝ).2.1.1 (fun _ => μ) :=
  ((facilityLocationModel (Fin 2) ℝ).2.1.2 _).mpr fun _ _ _ _ ⟨_, _, _, hi⟩ => lt_irrefl _ hi

-- With one agent, placing the facility at the report has social cost zero.
example : (facilityLocationModel Unit ℝ).2.2.1.1 (fun x => diracProba (x ())) 0 :=
  ((facilityLocationModel Unit ℝ).2.2.1.2 _ _).mpr fun x => by
    simp [diracProba, MathlibExt.GameTheory.MetricFacilityLocation.socialCost]

-- With one agent, placing the facility at the report has maximum cost zero.
example : (facilityLocationModel Unit ℝ).2.2.2.1 (fun x => diracProba (x ())) 0 :=
  ((facilityLocationModel Unit ℝ).2.2.2.2 _ _).mpr fun x => by
    simp [diracProba, MathlibExt.GameTheory.MetricFacilityLocation.maxCost]

end MathlibExtTest.GameTheory.MetricFacilityLocationModel
