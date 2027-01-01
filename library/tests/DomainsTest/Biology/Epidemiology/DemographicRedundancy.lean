/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.DemographicRedundancy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for demographic redundancy at and above the mortality threshold -/

open WantedExt.Biology.DemographicRedundancyWanted

namespace DomainsTest.Biology.Epidemiology.DemographicRedundancy

-- Susceptible net growth is one. Half the births to infecteds are infected.
private noncomputable def model (m : ℝ) : Params :=
  ⟨0, ![3, 1], 0, ![1, 1, 2], ![0, 0, m], ![1, 0], 1 / 2⟩

private lemma admissible {m : ℝ} (hm : 0 ≤ m) : (model m).Admissible := by
  norm_num [model, Params.Admissible, Fin.forall_fin_succ, hm]

-- At the threshold the second transmission vanishes without requiring infected deaths.
example : ∃ r, SIRSRepresentative (model 2) r 0 ∧ ConstantPopulation r := by
  obtain ⟨_, _, _, _, _, _, reps⟩ :=
    demographic_redundancy (model 2) (admissible (by norm_num)) rfl
  have order : (model 2).shifted.β 1 < (model 2).shifted.β 0 := by
    norm_num [model, Params.shifted, Params.netGrowth]
  apply (reps order).2.2
  norm_num [model, Params.excessMortality, Params.netGrowth]

-- For m = 3 the second shifted transmission is negative. A zero first compartment and
-- nonunit population still give the predicted fractional velocity.
example : normalizedVelocity (model 3).field ![0, 2, 2] = ![1, -1 / 4, -3 / 4] := by
  obtain ⟨_, _, _, velocity, _⟩ := demographic_redundancy (model 3) (admissible (by norm_num)) rfl
  have h : PopulationState ![0, 2, 2] := by
    norm_num [PopulationState, population, Fin.sum_univ_three, Fin.forall_fin_succ]
  rw [velocity _ h]
  funext i
  fin_cases i <;> norm_num [model, Params.shifted, Params.netGrowth, ReducedParams.field,
    fractions, population, Fin.sum_univ_three]

end DomainsTest.Biology.Epidemiology.DemographicRedundancy
