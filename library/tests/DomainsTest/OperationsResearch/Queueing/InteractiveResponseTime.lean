/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.OperationsResearch.Queueing.InteractiveResponseTime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Measure.Real

/-! # The response time law on a window with unfinished work -/

open MeasureTheory Set OperationsResearch.Queueing

namespace DomainsTest.OperationsResearch.Queueing.InteractiveResponseTime

private noncomputable def observed : ObservationInterval Empty where
  duration := 10
  duration_pos := by norm_num
  arrivals := 1
  completions := 1
  accumulatedTime := 4
  accumulatedTime_nonneg := by norm_num
  resourceCompletions := Empty.elim
  busyTime := Empty.elim
  busyTime_mem_Icc i := i.elim

-- The first user's wait begins before the window; the second's continues past it.
private def waits (i : Fin 2) : Set ℝ := if i = 0 then Ioc (-4) 2 else Ioc 8 13

example :
    let μ := volume.restrict (Ioc 0 observed.duration)
    let Z := (∑ i, μ.real (waits i)ᶜ) / observed.completions
    Z = 16 ∧ observed.residenceTime = some (2 / observed.throughput - Z) ∧
      2 / observed.throughput - Z = 4 := by
  intro μ Z
  have hw (i) : MeasurableSet (waits i) := by unfold waits; split <;> exact measurableSet_Ioc
  have len (i) : μ.real (waits i) = 2 := by
    rw [measureReal_restrict_apply (hw i)]
    fin_cases i <;> norm_num [waits, observed, Ioc_inter_Ioc, Real.volume_real_Ioc]
  have hacc : observed.accumulatedTime = ∑ i, μ.real (waits i) := by norm_num [len, observed]
  have ⟨hR, _, hlaw⟩ := observed.interactive_response_time_law (by decide) waits
    (fun i ↦ (hw i).nullMeasurableSet) hacc
  have whole : μ.real univ = 10 := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc]; norm_num [observed]
  have think (i) : μ.real (waits i)ᶜ = 8 := by rw [measureReal_compl (hw i), len, whole]; norm_num
  have hZ : Z = 16 := by norm_num [Z, think, observed]
  change observed.accumulatedTime / observed.completions = 2 / observed.throughput - Z at hlaw
  exact ⟨hZ, hR.trans (congrArg some hlaw), hlaw.symm.trans (by norm_num [observed])⟩

end DomainsTest.OperationsResearch.Queueing.InteractiveResponseTime
