/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.RealTime.CriticalInstant
import Mathlib.Tactic.FinCases

/-!
# Tests for the critical instant theorem

Two tasks with equal priority have (cost, period) pairs (2, 4) and (1, 7).
The index tie-break lets the first task delay the second by two slots.
-/

namespace Cslib.Scheduling.RealTime

private def pair (φ : Fin 2 → ℕ) : TaskSet (Fin 2) := fun i ↦
  ⟨if i = 0 then 2 else 1, if i = 0 then 4 else 7, φ i, by split <;> decide,
    by split <;> decide⟩

private def tied : PriorityRule (Fin 2) ℕ := fun _ _ ↦ 0

-- Only the two first requests have to be checked, not every request in a hyperperiod.
private theorem pair_feasible (φ : Fin 2 → ℕ) :
    Feasible (pair φ) (produceSchedule (pair φ) tied) := by
  apply (critical_instant_theorem (pair fun _ ↦ 0) tied (fun _ _ _ ↦ rfl)).2 _ φ
  intro i
  fin_cases i <;> decide

-- A feasible rule preferring the seven-slot period certifies the opposite, rate-monotonic order.
example (φ : Fin 2 → ℕ) :
    Feasible (pair φ) (produceSchedule (pair φ) (fun i _ ↦ (pair φ i).T)) := by
  let longerFirst : PriorityRule (Fin 2) ℕ := fun i _ ↦ if i = 0 then 1 else 0
  have fixed : IsFixedPriority (Fin 2) ℕ longerFirst := fun _ _ _ ↦ rfl
  apply rate_monotonic_optimality (π := ℕ) (pair fun _ ↦ 0) _ φ
  refine ⟨longerFirst, fixed, ?_⟩
  apply (critical_instant_theorem (pair fun _ ↦ 0) longerFirst fixed).2
  intro i
  fin_cases i <;> decide

private def offsets (i : Fin 2) : ℕ := if i = 0 then 0 else 1

-- At time 8, request 1 of task 1 coincides with request 2 of task 0. Its last slot is 10.
private theorem later_response :
    responseTime (pair offsets) (produceSchedule (pair offsets) tied) 1 1 = some 3 := by
  let A := pair offsets
  let σ := produceSchedule A tied
  apply responseTime_of_fulfilled A σ 1 1 11 _ (by decide)
  intro t ht
  exact (receivedWork_mono A σ 1 1 t 10 (by omega)).trans_lt (by decide)

-- This three-slot response, not the seven-slot deadline, bounds every phasing and request.
example (ψ : Fin 2 → ℕ) (l r : ℕ)
    (resp : responseTime (pair ψ) (produceSchedule (pair ψ) tied) 1 l = some r) : r ≤ 3 := by
  have critical := (critical_instant_theorem (pair fun _ ↦ 0) tied (fun _ _ _ ↦ rfl)).1
  obtain ⟨m, hm, bound⟩ := critical pair_feasible offsets 1 1 (by
    intro j hj
    fin_cases j
    · exact ⟨2, rfl⟩
    · simp [tied] at hj)
  obtain rfl : 3 = m := Option.some.inj (later_response.symm.trans hm)
  exact bound ψ l r resp

end Cslib.Scheduling.RealTime
