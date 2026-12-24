/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ThresholdLockdownSIR

@[expose] public section

open Real Set
open Domains.Biology.Epidemiology.ThresholdLockdownSIR
open MathlibExt.Analysis.ODE.FilippovSolution

namespace DomainsTest.Biology.Epidemiology.ThresholdLockdownSIR

/-- Below the threshold the field is the uncontrolled `β`-SIR field: with `β = 2`, `γ = 1`,
`k = 1/2` at `(x, y, z) = (1, 1/4, 0)` it is `(-1/2, 1/4, 1/4)`. -/
example : lockdownField 2 1 1 (1 / 2) (1, 1 / 4, 0) = (-1 / 2, 1 / 4, 1 / 4) := by
  have h : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  simp only [lockdownField, feedbackField, lockdownContact, h, ↓reduceIte]
  ext <;> norm_num

/-- At the threshold the field takes the reduced contact rate `β̄ = 1`: at `(1, 1/2, 0)` it is
`(-1/2, 0, 1/2)`, whereas the uncontrolled field there is `(-1, 1/2, 1/2)`. -/
example : lockdownField 2 1 1 (1 / 2) (1, 1 / 2, 0) = (-1 / 2, 0, 1 / 2) := by
  simp only [lockdownField, feedbackField, lockdownContact, lt_irrefl, ↓reduceIte]
  ext <;> norm_num

/-- The two one-sided limits at the threshold differ, so the sliding segment of Filippov values
is not a single point. -/
example : feedbackField (fun _ => (2 : ℝ)) 1 (1, 1 / 2, 0) ≠
    feedbackField (fun _ => (1 : ℝ)) 1 (1, 1 / 2, 0) := by
  intro h
  have := congrArg (fun q : ℝ × ℝ × ℝ => q.1) h
  norm_num [feedbackField] at this

/-- On the threshold the whole segment between the two one-sided fields consists of Filippov
values of the threshold field. -/
example : segment ℝ (feedbackField (fun _ => (2 : ℝ)) 1 (1, 1 / 2, 0))
    (feedbackField (fun _ => (1 : ℝ)) 1 (1, 1 / 2, 0)) ⊆
    filippovSet (lockdownField 2 1 1 (1 / 2)) (1, 1 / 2, 0) :=
  segment_subset_filippovSet_lockdownField rfl

/-- Away from the threshold the threshold field is continuous. -/
example : ContinuousAt (lockdownField 2 1 1 (1 / 2)) (1, 1 / 4, 0) :=
  continuousAt_lockdownField (by norm_num)

/-- The initial infected fraction is the peak when the reproduction ratio is critical. -/
example (ε : ℝ) : uncontrolledPeak ε (1 - ε) = ε := uncontrolledPeak_of_eq ε

example (ε ρ : ℝ) : lockdownFloor ε ρ (1 - ε) = ε := lockdownFloor_of_eq

/-- When the reduced rate keeps the orbit's final susceptible fraction above `1 - ε`, the floor
is the initial infected fraction. -/
example (ε ρ ρ' : ℝ) (h : 1 - ε < ρ') : lockdownFloor ε ρ ρ' = ε := by
  simp [lockdownFloor, not_le.mpr h]

/-- The floor with the logarithm term: `m(1/10, 1/5, 2/5) = 3/5 + (1/5) log (4/9)`. -/
example : lockdownFloor (1 / 10) (1 / 5) (2 / 5) = 3 / 5 + 1 / 5 * log (4 / 9) := by
  have h : (2 / 5 : ℝ) ≤ 1 - 1 / 10 := by norm_num
  have h2 : (2 / 5 : ℝ) / (1 - 1 / 10) = 4 / 9 := by norm_num
  simp only [lockdownFloor, h, ↓reduceIte, h2]
  norm_num

end DomainsTest.Biology.Epidemiology.ThresholdLockdownSIR
