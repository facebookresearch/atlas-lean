/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.FixedHorizonEventStatus
import Mathlib.Tactic.NormNum

/-! # Regressions for the fixed-horizon event status of right-censored follow-up -/

open WantedExt.Biology.FixedHorizonEventStatusWanted
open MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime

namespace DomainsTest.Biology.Epidemiology.FixedHorizonEventStatus

/-- An event observed before the horizon is Yes. -/
example : fixedHorizonEventStatus.1 5 (3, true) = some true := by
  norm_num [fixedHorizonEventStatus]

/-- An event observed after the horizon is No. -/
example : fixedHorizonEventStatus.1 5 (7, true) = some false := by
  norm_num [fixedHorizonEventStatus]

/-- Follow-up ending before the horizon without an event is Unknown. -/
example : fixedHorizonEventStatus.1 5 (3, false) = none := by
  norm_num [fixedHorizonEventStatus]

/-- Follow-up ending exactly at the horizon without an event is No. -/
example : fixedHorizonEventStatus.1 5 (5, false) = some false := by
  norm_num [fixedHorizonEventStatus]

/-- An event exactly at the horizon is Yes. -/
example : fixedHorizonEventStatus.1 5 (5, true) = some true := by
  norm_num [fixedHorizonEventStatus]

/-- A first event at `7` censored at `3` gives the observation `(3, false)`, which is Unknown for
the horizon `5`; by the specification, the first-event times `5` and `6` give the same
observation. -/
example : fixedHorizonEventStatus.1 5 (censoredObsMap (7, 3)) = none ∧
    ∃ tYes tNo : ℝ, 0 ≤ tYes ∧ 0 ≤ tNo ∧
      censoredObsMap (tYes, 3) = censoredObsMap (7, 3) ∧
      censoredObsMap (tNo, 3) = censoredObsMap (7, 3) ∧ tYes ≤ 5 ∧ 5 < tNo := by
  have h := fixedHorizonEventStatus.2 5 7 3 (by norm_num) (by norm_num) (by norm_num)
  have hnone : fixedHorizonEventStatus.1 5 (censoredObsMap (7, 3)) = none :=
    h.2.2.1.2 ⟨by norm_num [censoredObsMap, obsTime], by norm_num [censoredObsMap]⟩
  exact ⟨hnone, h.2.2.2.2.2 hnone⟩

end DomainsTest.Biology.Epidemiology.FixedHorizonEventStatus
