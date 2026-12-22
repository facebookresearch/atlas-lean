/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.PopulationAttributableFractionLevinNoConfounding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Domains.Biology.StatisticalGenetics.PopulationAttributableFraction
open WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted

-- An unconfounded three-stratum model in which both the exposure probability and the unexposed
-- risk vary across strata: `e` and `r₀` are uncorrelated under the uniform stratum weights.
private noncomputable def weights : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
private noncomputable def exposure : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]
private noncomputable def baseline : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 2]
private noncomputable def exposed : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1]

-- Independent calculation from the stratum sums: no confounding holds (both means of `r₀` are
-- `5 / 12`), and Levin's formula with the crude risk ratio `9 / 5` and the causal attributable
-- fraction are both `2 / 7`.
example :
    let Pe := ∑ z, weights z * exposure z
    let C := ∑ z, weights z * exposure z * baseline z
    let B := ∑ z, weights z * (1 - exposure z) * baseline z
    let A := ∑ z, weights z * exposure z * exposed z
    let RR := (A / Pe) / (B / (1 - Pe))
    Pe = 1 / 2 ∧ C / Pe = 5 / 12 ∧ B / (1 - Pe) = 5 / 12 ∧ RR = 9 / 5 ∧
      Pe * (RR - 1) / (1 + Pe * (RR - 1)) = 2 / 7 ∧
      1 - (∑ z, weights z * baseline z) / (A + B) = 2 / 7 := by
  norm_num [Fin.sum_univ_three, weights, exposure, baseline, exposed]

-- The public API gives the same values.
example :
    exposurePrevalence weights exposure = 1 / 2 ∧
      riskUnexposed weights exposure baseline = 5 / 12 ∧
      crudeRR weights exposure baseline exposed = 9 / 5 ∧
      levin (exposurePrevalence weights exposure) (crudeRR weights exposure baseline exposed) =
        2 / 7 ∧
      causalPAF weights exposure baseline exposed = 2 / 7 := by
  norm_num [exposurePrevalence, riskExposed, riskUnexposed, crudeRR, levin, causalPAF,
    observedRisk, Fin.sum_univ_three, weights, exposure, baseline, exposed]

-- The theorem under the page's conditions applies to this model.
example :
    levin (exposurePrevalence weights exposure) (crudeRR weights exposure baseline exposed) =
      causalPAF weights exposure baseline exposed := by
  refine levin_crudeRR_eq_causalPAF weights exposure baseline exposed ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro z
    fin_cases z <;> norm_num [weights]
  · norm_num [Fin.sum_univ_three, weights]
  · intro z
    fin_cases z <;> norm_num [exposure]
  · intro z
    fin_cases z <;> norm_num [exposure]
  · intro z
    fin_cases z <;> norm_num [baseline]
  · intro z
    fin_cases z <;> norm_num [baseline]
  · intro z
    fin_cases z <;> norm_num [exposed]
  · intro z
    fin_cases z <;> norm_num [exposed]
  · norm_num [riskUnexposed, exposurePrevalence, Fin.sum_univ_three, weights, exposure, baseline]
  · norm_num [riskUnexposed, exposurePrevalence, Fin.sum_univ_three, weights, exposure, baseline]

-- The general form applies to data outside the page's conditions: weights summing to `2` and a
-- negative unexposed risk. Both sides equal `3`.
example :
    levin (exposurePrevalence ![1, 1] ![1 / 4, 1 / 2])
        (crudeRR ![1, 1] ![1 / 4, 1 / 2] ![1, -2] ![1, 1]) =
      causalPAF ![1, 1] ![1 / 4, 1 / 2] ![1, -2] ![1, 1] ∧
    causalPAF (𝒵 := Fin 2) ![1, 1] ![1 / 4, 1 / 2] ![1, -2] ![1, 1] = 3 := by
  refine ⟨levin_crudeRR_eq_causalPAF_of_ne_zero _ _ _ _ ?_ ?_ ?_, ?_⟩ <;>
    norm_num [exposurePrevalence, riskUnexposed, observedRisk, causalPAF, Fin.sum_univ_two]

-- The general form needs a nonzero observed risk: in this one-stratum model the risk among the
-- unexposed is `1` and there is no confounding, but the observed risk is `0`, and Levin's formula
-- gives `0` while the causal attributable fraction is `1`.
example :
    riskUnexposed (𝒵 := Fin 1) ![1] ![1 / 2] ![1] = 1 ∧
      (∑ z, ![(1 : ℝ)] z * ![1 / 2] z * ![1] z) / exposurePrevalence ![1] ![1 / 2] =
        riskUnexposed ![1] ![1 / 2] ![1] ∧
      observedRisk (𝒵 := Fin 1) ![1] ![1 / 2] ![1] ![-1] = 0 ∧
      levin (exposurePrevalence ![1] ![1 / 2]) (crudeRR ![1] ![1 / 2] ![1] ![-1]) = 0 ∧
      causalPAF (𝒵 := Fin 1) ![1] ![1 / 2] ![1] ![-1] = 1 := by
  norm_num [exposurePrevalence, riskExposed, riskUnexposed, crudeRR, levin, causalPAF,
    observedRisk]

-- It also needs a nonzero risk among the unexposed: here that risk is `0`, the no-confounding
-- identity holds and the observed risk is `1 / 2`, but Levin's formula gives `-1` while the causal
-- attributable fraction is `1`.
example :
    riskUnexposed (𝒵 := Fin 1) ![1] ![1 / 2] ![0] = 0 ∧
      (∑ z, ![(1 : ℝ)] z * ![1 / 2] z * ![0] z) / exposurePrevalence ![1] ![1 / 2] =
        riskUnexposed ![1] ![1 / 2] ![0] ∧
      observedRisk (𝒵 := Fin 1) ![1] ![1 / 2] ![0] ![1] = 1 / 2 ∧
      levin (exposurePrevalence ![1] ![1 / 2]) (crudeRR ![1] ![1 / 2] ![0] ![1]) = -1 ∧
      causalPAF (𝒵 := Fin 1) ![1] ![1 / 2] ![0] ![1] = 1 := by
  norm_num [exposurePrevalence, riskExposed, riskUnexposed, crudeRR, levin, causalPAF,
    observedRisk]
