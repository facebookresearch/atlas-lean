/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.TwoStageContagion

/-!
# Equilibrium counts at and between the two thresholds
-/

namespace DomainsTest.Biology.TwoStageContagion

open Domains.Biology.TwoStageContagion

noncomputable section

private def model (β : ℝ) (hβ : 0 < β) : Params :=
  ⟨β, 1 / 4, 2, 1, 1, hβ, by norm_num, by norm_num, one_pos, one_pos, by norm_num⟩

private lemma thresholds (β : ℝ) (hβ : 0 < β) :
    (model β hβ).ρ < (model β hβ).rhoStar ∧ (model β hβ).critical = 15 / 16 := by
  have hs : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  norm_num [model, Params.rhoStar, Params.critical, Params.kappa, hs]

example : (model (15 / 4) (by norm_num)).endemic.encard = 1 := by
  obtain ⟨hr, hc⟩ := thresholds (15 / 4) (by norm_num)
  apply ((model _ _).endemic_count_of_lt_rhoStar hr).2.2.1
  rw [hc, Params.reproduction_eq]
  norm_num [model]

example : (model (31 / 8) (by norm_num)).endemic.encard = 2 := by
  obtain ⟨hr, hc⟩ := thresholds (31 / 8) (by norm_num)
  apply ((model _ _).endemic_count_of_lt_rhoStar hr).2.2.2.1
  · rw [hc, Params.reproduction_eq]
    norm_num [model]
  · norm_num [Params.reproduction_eq, model]

example : (model 4 (by norm_num)).endemic.encard = 1 := by
  have hr := (thresholds 4 (by norm_num)).1
  apply ((model _ _).endemic_count_of_lt_rhoStar hr).2.2.2.2
  norm_num [Params.reproduction_eq, model]

example : ¬ (model 4 (by norm_num)).diseaseFreeMatrix.IsHurwitz := by
  rw [Params.diseaseFreeMatrix_isHurwitz_iff]
  norm_num [Params.reproduction_eq, model]

end

end DomainsTest.Biology.TwoStageContagion
