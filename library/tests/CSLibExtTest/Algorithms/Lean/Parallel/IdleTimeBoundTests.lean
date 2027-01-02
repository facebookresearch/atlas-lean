/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Parallel.IdleTimeBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for idle time covered by a chain -/

open Set MeasureTheory

namespace Cslib.Algorithms.Lean.Parallel

private noncomputable def start (j : Fin 2) : ℝ := if j = 0 then 0 else 1 / 2
private noncomputable def duration (j : Fin 2) : ℝ := 1 / 2 - start j
private def machine (_ : Fin 2) : Fin 3 := 0

/-- The first job runs for half a time unit. Its successor takes no time at the finish. -/
example : latestFinish start duration = 1 / 2 ∧ duration 1 = 0 := by
  simp [latestFinish, duration, Finset.sup'_const, start]

/-- The other two processors are both idle during the first job. -/
example : processorIdleTimes start duration machine 1 = Ico 0 (1 / 2) ∧
    processorIdleTimes start duration machine 2 = Ico 0 (1 / 2) := by
  simp [processorIdleTimes, latestFinish, duration, Finset.sup'_const, machine]

/-- The two-task chain bounds the sum of idle times by one. -/
example : ∑ i, volume.real (processorIdleTimes start duration machine i) ≤ 1 := by
  have h := idle_time_le_of_covering_chain (· < ·) (by decide) start duration machine
    (by intro j; fin_cases j <;> norm_num [start])
    (by intro j; fin_cases j <;> norm_num [duration, start])
    (by intro u v hne _; fin_cases u <;> fin_cases v <;> simp_all [duration, start])
    (by intro u v hlt; fin_cases u <;> fin_cases v <;> simp_all [duration, start])
    Finset.univ Finset.univ_nonempty (by rw [Finset.coe_univ, isChain_univ_iff]; infer_instance)
    (by
      intro i t ht
      refine ⟨0, Finset.mem_univ _, ?_⟩
      simpa [latestFinish, duration, Finset.sup'_const, start] using ht.1)
  norm_num [Fin.sum_univ_succ, duration, start] at h ⊢
  exact h

end Cslib.Algorithms.Lean.Parallel
