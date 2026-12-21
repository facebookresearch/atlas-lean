/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.CaseOnlyInteractionRiskRatioInteractionEqCaseOnly
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.StatisticalGenetics.CaseOnlyInteractionRiskRatioInteractionEqCaseOnly`

On the positive table `a = 1, b = 5, c = 3, d = 1, e = 1, f = 2, g = 1, h = 1`, genotype and
exposure are independent in the population (`(g + h)(a + b) = (c + d)(e + f) = 12`), and both
the risk-ratio interaction and the case-only odds ratio equal `1/3`. Without population
independence the equality can fail: on `a = b = c = d = e = f = 1, g = h = 2` the risk-ratio
interaction is `1` while the case-only odds ratio is `2`.
-/

@[expose] public section

open WantedExt.Biology.StatisticalGenetics.CaseOnlyInteractionWanted
open Domains.Biology.StatisticalGenetics.CaseOnlyInteractionRiskRatioInteractionEqCaseOnly

namespace DomainsTest.Biology.StatisticalGenetics.CaseOnlyInteractionRiskRatioInteractionEqCaseOnly

/-- On a positive table with population independence, the theorem applies. -/
example : riskRatioInteraction 1 5 3 1 1 2 1 1 = caseOnlyOddsRatio 1 3 1 1 := by
  apply riskRatioInteraction_eq_caseOnly <;> norm_num

/-- The risk-ratio interaction on that table is `1/3`. -/
example : riskRatioInteraction 1 5 3 1 1 2 1 1 = 1 / 3 := by
  norm_num [riskRatioInteraction]

/-- The case-only odds ratio on that table is `1/3`. -/
example : caseOnlyOddsRatio 1 3 1 1 = 1 / 3 := by
  norm_num [caseOnlyOddsRatio]

/-- Without population independence the two sides can differ. -/
example : riskRatioInteraction 1 1 1 1 1 1 2 2 = 1 ∧ caseOnlyOddsRatio 1 1 1 2 = 2 ∧
    (2 + 2 : ℝ) * (1 + 1) ≠ (1 + 1) * (1 + 1) := by
  norm_num [riskRatioInteraction, caseOnlyOddsRatio]

end DomainsTest.Biology.StatisticalGenetics.CaseOnlyInteractionRiskRatioInteractionEqCaseOnly
