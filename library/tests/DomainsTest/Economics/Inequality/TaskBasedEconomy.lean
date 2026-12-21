/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Inequality.TaskBasedEconomy
import Mathlib.Tactic

/-!
# Tests for the task-based economy with dissipation shocks

The shock rule leaves no assets, membership in the steady-state correspondence is the two
conditions, a one-skill parameter choice is admissible, and the flow utility takes the values the
definition gives at zero consumption.
-/

namespace DomainsTest.Economics.Inequality.TaskBasedEconomy

open WantedExt.Economics.TaskBasedEconomy

/-- A dissipation shock consumes the household's wealth and leaves it with no assets. -/
example (Z : Type) [Fintype Z] (a : ℝ) :
    (taskBasedEconomyWithDissipationShocks Z).1.1 a = (a, 0) :=
  (taskBasedEconomyWithDissipationShocks Z).2.1 a

/-- A state belongs to the correspondence exactly when the parameters are admissible and the state
is a steady state. -/
example (Z : Type) [Fintype Z] (P : Parameters Z) (S : State Z) :
    S ∈ (taskBasedEconomyWithDissipationShocks Z).1.2 P ↔
      ValidParameters Z P ∧ IsSteadyState Z P S :=
  (taskBasedEconomyWithDissipationShocks Z).2.2 P S

/-- One skill type, with half of its tasks automated, no depreciation, and unit rates and risk
aversion. -/
noncomputable def oneSkill : Parameters Unit where
  population := fun _ => 1
  taskWeight := fun _ => 1
  automation := fun _ => 1 / 2
  productivity := fun _ => 1
  technology := 1
  depreciation := 0
  shockRate := 1
  discountRate := 1
  riskAversion := 1

/-- With one skill type and half of its tasks automated, the capital share is `1 / 2`. -/
theorem capitalShare_oneSkill : capitalShare Unit oneSkill = 1 / 2 := by
  simp [capitalShare, oneSkill]

/-- The one-skill parameters are admissible, so the parameter conditions can be met. -/
example : ValidParameters Unit oneSkill where
  populationPositive := fun _ => one_pos
  unitPopulation := by simp [oneSkill]
  taskWeightPositive := fun _ => one_pos
  unitTaskWeight := by simp [oneSkill]
  automationRange := fun _ => by norm_num [oneSkill]
  capitalShareRange := by rw [capitalShare_oneSkill]; norm_num
  depreciationNonnegative := le_rfl
  shockRatePositive := one_pos
  discountRatePositive := one_pos
  riskAversionPositive := one_pos

/-- At zero consumption the flow utility is `0` when the risk aversion is below `1`. -/
example : flowUtility (1 / 2) 0 = 0 := by
  norm_num [flowUtility]

/-- At zero consumption the flow utility is `-∞` when the risk aversion is at least `1`. -/
example : flowUtility 1 0 = ⊥ := by
  simp [flowUtility]

end DomainsTest.Economics.Inequality.TaskBasedEconomy
