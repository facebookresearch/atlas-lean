/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.CaseOnlyInteraction
import Mathlib.Tactic.NormNum

open WantedExt.Biology.StatisticalGenetics.CaseOnlyInteractionWanted

example (a b c d e f g h : ℝ) :
    riskRatioInteraction a b c d e f g h =
      (g / (g + h) / (a / (a + b))) /
        ((c / (c + d) / (a / (a + b))) * (e / (e + f) / (a / (a + b)))) := rfl

example (a b c d e f g h : ℝ) :
    oddsRatioInteraction a b c d e f g h =
      (b * g / (a * h)) / ((b * c / (a * d)) * (b * e / (a * f))) := rfl

example (a c e g : ℝ) : caseOnlyOddsRatio a c e g = a * g / (c * e) := rfl

example :
    ∃ a b c d e f g h : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧ 0 < g ∧ 0 < h ∧
      riskRatioInteraction a b c d e f g h = 1 ∧ oddsRatioInteraction a b c d e f g h = 1 ∧
      caseOnlyOddsRatio a c e g ≠ 1 := exists_caseOnly_ne_one

-- A positive normalized table with dependence both in the population and among the non-cases.
example :
    let a : ℝ := 1 / 6
    let b : ℝ := 1 / 6
    let c : ℝ := 1 / 12
    let d : ℝ := 1 / 12
    let e : ℝ := 1 / 12
    let f : ℝ := 1 / 12
    let g : ℝ := 1 / 6
    let h : ℝ := 1 / 6
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧ 0 < g ∧ 0 < h ∧
      a + b + c + d + e + f + g + h = 1 ∧
      (g + h) * (a + b) ≠ (c + d) * (e + f) ∧ b * h ≠ d * f ∧
      riskRatioInteraction a b c d e f g h = 1 ∧ oddsRatioInteraction a b c d e f g h = 1 ∧
      caseOnlyOddsRatio a c e g = 4 := by
  norm_num [riskRatioInteraction, oddsRatioInteraction, caseOnlyOddsRatio]

-- Independently compute both ratios from their formulas on a normalized table with non-case
-- independence but not population independence. The formula checks above connect them to the API.
example :
    let a : ℝ := 1 / 36
    let b : ℝ := 2 / 36
    let c : ℝ := 5 / 36
    let d : ℝ := 3 / 36
    let e : ℝ := 7 / 36
    let f : ℝ := 4 / 36
    let g : ℝ := 8 / 36
    let h : ℝ := 6 / 36
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧ 0 < g ∧ 0 < h ∧
      a + b + c + d + e + f + g + h = 1 ∧ b * h = d * f ∧
      (g + h) * (a + b) ≠ (c + d) * (e + f) ∧
      (b * g / (a * h)) / ((b * c / (a * d)) * (b * e / (a * f))) = 8 / 35 ∧
      a * g / (c * e) = 8 / 35 := by
  norm_num

-- The same table as counts tests the public theorem without a normalization step.
example : oddsRatioInteraction 1 2 5 3 7 4 8 6 = caseOnlyOddsRatio 1 5 7 8 := by
  apply oddsRatioInteraction_eq_caseOnly <;> norm_num

/-! ### The rare-disease limit -/

open Filter Topology

-- The rare-disease table: risks `ε ρ_ij` (with `ρ_00 = 1`) times the population frequencies of the
-- four strata, for cases and non-cases.
private noncomputable def rareTableSOR (πG πE ρ10 ρ01 ρ11 ε : ℝ) : ℝ :=
  oddsRatioInteraction
    (ε * ((1 - πG) * (1 - πE))) ((1 - ε) * ((1 - πG) * (1 - πE)))
    (ε * ρ10 * (πG * (1 - πE))) ((1 - ε * ρ10) * (πG * (1 - πE)))
    (ε * ρ01 * ((1 - πG) * πE)) ((1 - ε * ρ01) * ((1 - πG) * πE))
    (ε * ρ11 * (πG * πE)) ((1 - ε * ρ11) * (πG * πE))

-- Positive relative risks `ρ10 = 2`, `ρ01 = 3`, `ρ11 = 12`: the limit is `12 / (2 * 3) = 2`.
example : Tendsto (rareTableSOR (1 / 2) (1 / 3) 2 3 12) (𝓝[>] 0) (𝓝 2) := by
  have h := tendsto_oddsRatioInteraction_rare (πG := 1 / 2) (πE := 1 / 3) (ρ10 := 2) (ρ01 := 3)
    (ρ11 := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (12 : ℝ) / (2 * 3) = 2 by norm_num] at h
  exact h

-- Away from the limit the odds-ratio interaction differs from it: at `ε = 1/20` it is `153/38`.
example : rareTableSOR (1 / 2) (1 / 3) 2 3 12 (1 / 20) = 153 / 38 := by
  norm_num [rareTableSOR, oddsRatioInteraction]

-- The general form needs no sign condition: `ρ11 = -1` and `ρ10 = -2`, outside the page's
-- positive relative risks, still give the limit `ρ11 / (ρ10 ρ01) = -1 / (-2 * 3)`.
example : Tendsto (rareTableSOR (1 / 2) (1 / 3) (-2) 3 (-1)) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  have h := tendsto_oddsRatioInteraction_rare_of_ne_zero (πG := 1 / 2) (πE := 1 / 3)
    (ρ10 := -2) (ρ01 := 3) (ρ11 := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (-1 : ℝ) / (-2 * 3) = 1 / 6 by norm_num] at h
  exact h

-- `ρ11 = 0` gives the limit `0`.
example : Tendsto (rareTableSOR (1 / 2) (1 / 3) 2 3 0) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_oddsRatioInteraction_rare_of_ne_zero (πG := 1 / 2) (πE := 1 / 3)
    (ρ10 := 2) (ρ01 := 3) (ρ11 := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (0 : ℝ) / (2 * 3) = 0 by norm_num] at h
  exact h
