/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Actuarial.PooledClaimRatios
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the pooled claim ratios

The worked portfolio: class A has `100` car-years and four claims of `2,000` each, class B `50`
car-years and one claim of `7,000`, class C `50` car-years and no claims.

* The class ratios: A has frequency `0.04`, loss cost `80` and mean severity `2,000`, B has
  `0.02`, `140` and `7,000`, and C has frequency and loss cost `0` and no mean severity.

* Pooled, the portfolio has `200` car-years, `5` claims and paid loss `15,000`: frequency
  `0.025`, mean severity `3,000` and loss cost `75`.
* The exposure shares `1/2, 1/4, 1/4` give the frequency `0.025` and the loss cost `75`, the
  claim shares `4/5, 1/5` of the classes with claims give the mean severity `3,000`, and
  `0.025 · 3,000 = 75`.
* The equal-weight average `4,500` of the two observed class severities is not the pooled mean
  severity, and the pooled frequency times it is the spurious loss cost `112.50`, not `75`;
  dropping class C from the portfolio gives the loss cost `100`, not `75`.
* A portfolio of claim-free classes has frequency and loss cost `0` and no mean severity.
-/

namespace DomainsTest.Economics.Actuarial.PooledClaimRatios

open Domains.Economics.Actuarial ClaimRecord

/-- `100` car-years and four claims of `2,000` each. -/
noncomputable def classA : ClaimRecord where
  exposure := 100
  exposure_pos := by norm_num
  count := 4
  loss := fun _ => 2000
  loss_nonneg := fun _ => by norm_num

/-- `50` car-years and one claim of `7,000`. -/
noncomputable def classB : ClaimRecord where
  exposure := 50
  exposure_pos := by norm_num
  count := 1
  loss := fun _ => 7000
  loss_nonneg := fun _ => by norm_num

/-- `50` car-years and no claims. -/
noncomputable def classC : ClaimRecord where
  exposure := 50
  exposure_pos := by norm_num
  count := 0
  loss := Fin.elim0
  loss_nonneg := fun k => k.elim0

/-- The worked portfolio of the three classes. -/
noncomputable def portfolio : Fin 3 → ClaimRecord := ![classA, classB, classC]

@[simp] private theorem exposure_classA : classA.exposure = 100 := rfl
@[simp] private theorem exposure_classB : classB.exposure = 50 := rfl
@[simp] private theorem exposure_classC : classC.exposure = 50 := rfl
@[simp] private theorem count_classA : classA.count = 4 := rfl
@[simp] private theorem count_classB : classB.count = 1 := rfl
@[simp] private theorem count_classC : classC.count = 0 := rfl

@[simp] private theorem totalLoss_classA : classA.totalLoss = 8000 := by
  show ∑ _k : Fin 4, (2000 : ℝ) = 8000
  norm_num

@[simp] private theorem totalLoss_classB : classB.totalLoss = 7000 := by
  show ∑ _k : Fin 1, (7000 : ℝ) = 7000
  simp

@[simp] private theorem totalLoss_classC : classC.totalLoss = 0 := by
  show (∑ k : Fin 0, Fin.elim0 k : ℝ) = 0
  simp

private theorem exposure_portfolio : (pooled portfolio).exposure = 200 := by
  rw [(pooled_frequency_severity_lossCost portfolio).1.1, Fin.sum_univ_three]
  norm_num [portfolio]

private theorem count_portfolio : (pooled portfolio).count = 5 := by
  rw [(pooled_frequency_severity_lossCost portfolio).1.2.1, Fin.sum_univ_three]
  rfl

private theorem totalLoss_portfolio : (pooled portfolio).totalLoss = 15000 := by
  rw [(pooled_frequency_severity_lossCost portfolio).1.2.2, Fin.sum_univ_three]
  norm_num [portfolio]

-- The class ratios of the table: A has frequency `0.04`, loss cost `80` and mean severity `2,000`,
-- B has `0.02`, `140` and `7,000`, and C has frequency and loss cost `0` and no mean severity.
example : classA.frequency = 0.04 ∧ classA.lossCost = 80 ∧ classA.severity = some 2000 ∧
    classB.frequency = 0.02 ∧ classB.lossCost = 140 ∧ classB.severity = some 7000 ∧
    classC.frequency = 0 ∧ classC.lossCost = 0 ∧ classC.severity = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (severity_eq_none_iff _).2 rfl⟩
  · norm_num [frequency]
  · norm_num [lossCost]
  · rw [severity_of_pos _ (by norm_num)]
    norm_num
  · norm_num [frequency]
  · norm_num [lossCost]
  · rw [severity_of_pos _ (by norm_num)]
    norm_num
  · norm_num [frequency]
  · norm_num [lossCost]

-- Pooled directly: frequency `5 / 200 = 0.025`, mean severity `15,000 / 5 = 3,000` and loss
-- cost `15,000 / 200 = 75`.
example : (pooled portfolio).frequency = 0.025 := by
  rw [frequency, count_portfolio, exposure_portfolio]
  norm_num

example : (pooled portfolio).severity = some 3000 := by
  rw [severity_of_pos _ (by rw [count_portfolio]; norm_num), totalLoss_portfolio,
    count_portfolio]
  norm_num

example : (pooled portfolio).lossCost = 75 := by
  rw [lossCost, totalLoss_portfolio, exposure_portfolio]
  norm_num

-- The exposure-weighted averages: `0.5 · 0.04 + 0.25 · 0.02 + 0.25 · 0 = 0.025` and
-- `0.5 · 80 + 0.25 · 140 + 0.25 · 0 = 75`.
example : (pooled portfolio).frequency = 1 / 2 * 0.04 + 1 / 4 * 0.02 + 1 / 4 * 0 := by
  rw [(pooled_frequency_severity_lossCost portfolio).2.1]
  norm_num [Fin.sum_univ_three, portfolio, frequency]

example : (pooled portfolio).lossCost = 1 / 2 * 80 + 1 / 4 * 140 + 1 / 4 * 0 := by
  rw [(pooled_frequency_severity_lossCost portfolio).2.2.1]
  norm_num [Fin.sum_univ_three, portfolio, lossCost]

-- The claim-weighted average over the classes with claims: `0.8 · 2,000 + 0.2 · 7,000 = 3,000`.
example : (pooled portfolio).severity = some (4 / 5 * 2000 + 1 / 5 * 7000) := by
  obtain ⟨⟨-, hc, -⟩, -, -, hsev, -, -⟩ := pooled_frequency_severity_lossCost portfolio
  have hN : 0 < ∑ j, (portfolio j).count := by rw [← hc, count_portfolio]; norm_num
  rw [hsev hN ![2000, 7000, 0] (fun j hj => by
    fin_cases j
    · rw [severity_of_pos _ hj]
      norm_num [portfolio]
    · rw [severity_of_pos _ hj]
      norm_num [portfolio]
    · exact absurd hj (by simp [portfolio]))]
  rw [Finset.sum_filter, Fin.sum_univ_three]
  norm_num [portfolio, Fin.sum_univ_three]

-- The second route: `0.025 · 3,000 = 75`.
example : (pooled portfolio).lossCost = 0.025 * 3000 := by
  obtain ⟨-, -, -, -, hfac, -⟩ := pooled_frequency_severity_lossCost portfolio
  rw [hfac 3000 (by
    rw [severity_of_pos _ (by rw [count_portfolio]; norm_num), totalLoss_portfolio,
      count_portfolio]
    norm_num), frequency, count_portfolio, exposure_portfolio]
  norm_num

-- Negative witness: the equal-weight average `(2,000 + 7,000) / 2 = 4,500` of the observed class
-- severities is not the pooled mean severity.
example : (pooled portfolio).severity ≠ some ((2000 + 7000) / 2) := by
  rw [severity_of_pos _ (by rw [count_portfolio]; norm_num), totalLoss_portfolio,
    count_portfolio]
  norm_num

-- Negative witness: the pooled frequency times the equal-weight average severity `4,500` is the
-- spurious loss cost `0.025 · 4,500 = 112.50`, not the pooled loss cost `75`.
example : (pooled portfolio).frequency * ((2000 + 7000) / 2) = 112.5 ∧
    (pooled portfolio).frequency * ((2000 + 7000) / 2) ≠ (pooled portfolio).lossCost := by
  rw [frequency, lossCost, count_portfolio, exposure_portfolio, totalLoss_portfolio]
  norm_num

-- Negative witness: dropping class C from the portfolio gives the loss cost
-- `15,000 / 150 = 100`, not `75`.
example : (pooled ![classA, classB]).lossCost = 100 := by
  obtain ⟨⟨he, -, hL⟩, -⟩ := pooled_frequency_severity_lossCost ![classA, classB]
  rw [lossCost, hL, he, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

-- A portfolio of claim-free classes has frequency and loss cost `0` and no mean severity.
example : (pooled ![classC, classC]).frequency = 0 ∧ (pooled ![classC, classC]).lossCost = 0 ∧
    (pooled ![classC, classC]).severity = none :=
  (pooled_frequency_severity_lossCost ![classC, classC]).2.2.2.2.2 fun j => by
    fin_cases j <;> rfl

end DomainsTest.Economics.Actuarial.PooledClaimRatios
