/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.LogisticDisplacement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # Regressions for logistic displacement under differential reporting -/

set_option autoImplicit false

open Real Filter
open scoped Topology
open Domains.Biology.LogisticDisplacement
open MathlibExt.Biology.Dynamics.Logistic (logistic logistic_zero)

namespace DomainsTest.Biology.LogisticDisplacement

/-! ### The true frequency is logistic with slope `r₂ - r₁`

With `a₁ = 1`, `a₂ = 3`, `r₁ = 0.1` and `r₂ = 0.4`, the growth advantage is `0.3 > 0`. -/

/-- The frequency is the logistic curve at every time. -/
example (t : ℝ) :
    (3 : ℝ) * exp (0.4 * t) / (1 * exp (0.1 * t) + 3 * exp (0.4 * t)) =
      logistic (0.4 - 0.1) 1 (3 / (1 + 3)) t := by
  obtain ⟨hp, -, -, -⟩ :=
    logisticDisplacement_differentialReporting (a₁ := 1) (a₂ := 3) 0.1 0.4
      (by norm_num) (by norm_num)
  exact hp t

/-- At time zero the frequency is the initial share `3 / 4`. -/
example : (3 : ℝ) * exp (0.4 * 0) / (1 * exp (0.1 * 0) + 3 * exp (0.4 * 0)) = 3 / 4 := by
  obtain ⟨hp, -, -, -⟩ :=
    logisticDisplacement_differentialReporting (a₁ := 1) (a₂ := 3) 0.1 0.4
      (by norm_num) (by norm_num)
  have e := hp 0
  rw [logistic_zero _ one_ne_zero] at e
  have e2 : (3 : ℝ) / (1 + 3) = 3 / 4 := by norm_num
  rw [e2] at e
  exact e

/-- The log-odds rise by `0.3` per unit time: the difference of the log-odds at `t = 1` and
`t = 0` is the growth-rate difference. -/
example : log ((3 : ℝ) * exp (0.4 * 1) / (1 * exp (0.1 * 1) + 3 * exp (0.4 * 1)) /
      (1 - 3 * exp (0.4 * 1) / (1 * exp (0.1 * 1) + 3 * exp (0.4 * 1)))) -
    log (3 * exp (0.4 * 0) / (1 * exp (0.1 * 0) + 3 * exp (0.4 * 0)) /
      (1 - 3 * exp (0.4 * 0) / (1 * exp (0.1 * 0) + 3 * exp (0.4 * 0)))) = 0.3 := by
  obtain ⟨-, hlogit, -, -⟩ :=
    logisticDisplacement_differentialReporting (a₁ := 1) (a₂ := 3) 0.1 0.4
      (by norm_num) (by norm_num)
  have e1 : log (3 * exp (0.4 * 1) / (1 * exp (0.1 * 1) + 3 * exp (0.4 * 1)) /
      (1 - 3 * exp (0.4 * 1) / (1 * exp (0.1 * 1) + 3 * exp (0.4 * 1)))) =
      log (3 / 1) + (0.4 - 0.1) * 1 := hlogit 1
  have e0 : log (3 * exp (0.4 * 0) / (1 * exp (0.1 * 0) + 3 * exp (0.4 * 0)) /
      (1 - 3 * exp (0.4 * 0) / (1 * exp (0.1 * 0) + 3 * exp (0.4 * 0)))) =
      log (3 / 1) + (0.4 - 0.1) * 0 := hlogit 0
  linear_combination e1 - e0

/-- With positive growth advantage the frequency tends to fixation. -/
example : Tendsto (fun t : ℝ => (3 : ℝ) * exp (0.4 * t) /
    (1 * exp (0.1 * t) + 3 * exp (0.4 * t))) atTop (𝓝 1) := by
  obtain ⟨-, -, hlim, -⟩ :=
    logisticDisplacement_differentialReporting (a₁ := 1) (a₂ := 3) 0.1 0.4
      (by norm_num) (by norm_num)
  exact hlim (by norm_num)

/-! ### The reported share under differential reporting

With reporting probabilities `x₁ = 0.5` and `x₂ = 0.8`, the reported share is logistic with
scaled initial amplitudes. -/

/-- The reported share is the logistic curve with initial amplitudes `a₁ * x₁`, `a₂ * x₂`. -/
example (t : ℝ) : (3 : ℝ) * 0.8 * exp (0.4 * t) /
    (1 * 0.5 * exp (0.1 * t) + 3 * 0.8 * exp (0.4 * t)) =
    logistic (0.4 - 0.1) 1 (3 * 0.8 / (1 * 0.5 + 3 * 0.8)) t := by
  obtain ⟨-, -, -, hrep⟩ :=
    logisticDisplacement_differentialReporting (a₁ := 1) (a₂ := 3) 0.1 0.4
      (by norm_num) (by norm_num)
  obtain ⟨hq, -, -, -⟩ :=
    hrep 0.5 0.8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact hq t

/-- The reported log-odds rise by the same `0.3` per unit time: reporting preserves the slope. -/
example : log ((3 : ℝ) * 0.8 * exp (0.4 * 1) /
      (1 * 0.5 * exp (0.1 * 1) + 3 * 0.8 * exp (0.4 * 1)) /
      (1 - 3 * 0.8 * exp (0.4 * 1) / (1 * 0.5 * exp (0.1 * 1) + 3 * 0.8 * exp (0.4 * 1)))) -
    log (3 * 0.8 * exp (0.4 * 0) / (1 * 0.5 * exp (0.1 * 0) + 3 * 0.8 * exp (0.4 * 0)) /
      (1 - 3 * 0.8 * exp (0.4 * 0) / (1 * 0.5 * exp (0.1 * 0) + 3 * 0.8 * exp (0.4 * 0)))) =
    0.3 := by
  obtain ⟨-, -, -, hrep⟩ :=
    logisticDisplacement_differentialReporting (a₁ := 1) (a₂ := 3) 0.1 0.4
      (by norm_num) (by norm_num)
  obtain ⟨-, hqlogit, -, -⟩ :=
    hrep 0.5 0.8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e1 : log (3 * 0.8 * exp (0.4 * 1) / (1 * 0.5 * exp (0.1 * 1) + 3 * 0.8 * exp (0.4 * 1)) /
      (1 - 3 * 0.8 * exp (0.4 * 1) / (1 * 0.5 * exp (0.1 * 1) + 3 * 0.8 * exp (0.4 * 1)))) =
      log (3 * 0.8 / (1 * 0.5)) + (0.4 - 0.1) * 1 := hqlogit 1
  have e0 : log (3 * 0.8 * exp (0.4 * 0) / (1 * 0.5 * exp (0.1 * 0) + 3 * 0.8 * exp (0.4 * 0)) /
      (1 - 3 * 0.8 * exp (0.4 * 0) / (1 * 0.5 * exp (0.1 * 0) + 3 * 0.8 * exp (0.4 * 0)))) =
      log (3 * 0.8 / (1 * 0.5)) + (0.4 - 0.1) * 0 := hqlogit 0
  linear_combination e1 - e0

/-- Reporting shifts the log-odds by `log (0.8 / 0.5)` at every time. -/
example (t : ℝ) :
    log ((3 : ℝ) * 0.8 * exp (0.4 * t) / (1 * 0.5 * exp (0.1 * t) + 3 * 0.8 * exp (0.4 * t)) /
      (1 - 3 * 0.8 * exp (0.4 * t) / (1 * 0.5 * exp (0.1 * t) + 3 * 0.8 * exp (0.4 * t)))) =
    log (3 * exp (0.4 * t) / (1 * exp (0.1 * t) + 3 * exp (0.4 * t)) /
      (1 - 3 * exp (0.4 * t) / (1 * exp (0.1 * t) + 3 * exp (0.4 * t)))) +
    log (0.8 / 0.5) := by
  obtain ⟨-, -, -, hrep⟩ :=
    logisticDisplacement_differentialReporting (a₁ := 1) (a₂ := 3) 0.1 0.4
      (by norm_num) (by norm_num)
  obtain ⟨-, -, hshift, -⟩ :=
    hrep 0.5 0.8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact hshift t

/-! ### Equal growth rates give a constant reported share

With `r₁ = r₂ = 0.2`, the reported share is constant in time for any reporting probabilities. -/

/-- With equal growth rates the reported share is the constant `3 * 0.8 / (1 * 0.5 + 3 * 0.8)`. -/
example (t : ℝ) : (3 : ℝ) * 0.8 * exp (0.2 * t) /
    (1 * 0.5 * exp (0.2 * t) + 3 * 0.8 * exp (0.2 * t)) = 3 * 0.8 / (1 * 0.5 + 3 * 0.8) := by
  obtain ⟨-, -, -, hrep⟩ :=
    logisticDisplacement_differentialReporting (a₁ := 1) (a₂ := 3) 0.2 0.2
      (by norm_num) (by norm_num)
  obtain ⟨-, -, -, hconst⟩ :=
    hrep 0.5 0.8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact hconst rfl t

/-- That constant is `24 / 29`, not the true initial share `3 / 4`. -/
example (t : ℝ) : (3 : ℝ) * 0.8 * exp (0.2 * t) /
    (1 * 0.5 * exp (0.2 * t) + 3 * 0.8 * exp (0.2 * t)) = 24 / 29 := by
  obtain ⟨-, -, -, hrep⟩ :=
    logisticDisplacement_differentialReporting (a₁ := 1) (a₂ := 3) 0.2 0.2
      (by norm_num) (by norm_num)
  obtain ⟨-, -, -, hconst⟩ :=
    hrep 0.5 0.8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e := hconst rfl t
  have e2 : (3 : ℝ) * 0.8 / (1 * 0.5 + 3 * 0.8) = 24 / 29 := by norm_num
  rw [e2] at e
  exact e

end DomainsTest.Biology.LogisticDisplacement
