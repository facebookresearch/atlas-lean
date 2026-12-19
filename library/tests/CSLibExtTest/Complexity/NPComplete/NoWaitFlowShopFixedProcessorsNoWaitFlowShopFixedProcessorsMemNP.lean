/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessorsNoWaitFlowShopFixedProcessorsMemNP
import Mathlib.Tactic.FinCases

/-!
# Tests for fixed-processor no-wait flow-shop scheduling

Two jobs with four unit tasks test processor injectivity, separation, within-job disjointness,
the deadline and every no-wait transition. Rejection tests cover undecodable inputs, an
incorrect processor count, malformed job rows and a zero deadline.
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open NoWaitFlowShopFixedProcessors
open NoWaitFlowShopScheduling

private abbrev twoJobs : NoWaitFlowShopSchedulingInstance :=
  (4, [[1, 1, 1, 1], [1, 1, 1, 1]], 8)

private def starts (p : Fin 4) (j : Fin 2) : ℕ := 4 * j.val + p.val

private theorem unit_task (p : Fin 4) (j : Fin 2) : taskLength twoJobs p j = 1 := by
  fin_cases p <;> fin_cases j <;> rfl

private theorem twoJobs_feasible : NoWaitFlowShopSchedulingFeasible twoJobs := by
  refine ⟨starts, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro p j k h
    apply Fin.ext
    dsimp [starts] at h
    omega
  · intro p j k h
    rw [unit_task]
    dsimp [starts] at h ⊢
    omega
  · intro j p q hpq
    apply Set.disjoint_left.mpr
    intro t hp hq
    simp only [Set.mem_Ico, unit_task, starts] at hp hq
    have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    omega
  · intro p j
    rw [unit_task]
    dsimp [starts, twoJobs]
    omega
  · intro j p q h
    rw [unit_task]
    dsimp [starts]
    omega
  · intro j p q h
    rw [unit_task]
    dsimp [starts]
    omega

private abbrev tightDeadline : NoWaitFlowShopSchedulingInstance :=
  (4, [[1, 1, 1, 1]], 3)

private theorem tight_unit_task (p : Fin 4) (j : Fin 1) :
    taskLength tightDeadline p j = 1 := by
  fin_cases p <;> fin_cases j <;> rfl

private theorem tightDeadline_infeasible : ¬NoWaitFlowShopSchedulingFeasible tightDeadline := by
  rintro ⟨σ, ⟨⟨_, _, _, hd⟩, _⟩, hn⟩
  have h01 := hn 0 0 1 rfl
  have h12 := hn 0 1 2 rfl
  have h23 := hn 0 2 3 rfl
  have hend := hd 3 0
  simp only [tight_unit_task] at h01 h12 h23 hend
  omega

example : noWaitFlowShopFixedProcessorsDec 4 (bitEncode tightDeadline) = false := by
  classical
  simp [noWaitFlowShopFixedProcessorsDec, tightDeadline_infeasible]

example : NoWaitFlowShopFixedProcessors.WellFormed 4 twoJobs := by
  simp [NoWaitFlowShopFixedProcessors.WellFormed,
    NoWaitFlowShopScheduling.WellFormed]

example : noWaitFlowShopFixedProcessorsDec 4 (bitEncode twoJobs) = true := by
  classical
  have hw : NoWaitFlowShopFixedProcessors.WellFormed 4 twoJobs := by
    simp [NoWaitFlowShopFixedProcessors.WellFormed,
      NoWaitFlowShopScheduling.WellFormed]
  simp [noWaitFlowShopFixedProcessorsDec, hw, twoJobs_feasible]

example : noWaitFlowShopFixedProcessorsDec 5 (bitEncode twoJobs) = false := by
  classical
  simp [noWaitFlowShopFixedProcessorsDec,
    NoWaitFlowShopFixedProcessors.WellFormed, twoJobs]

example : noWaitFlowShopFixedProcessorsDec 4 [] = false := by
  rfl

example : noWaitFlowShopFixedProcessorsDec 4
    (bitEncode ((4, [[1, 1, 1]], 8) : NoWaitFlowShopSchedulingInstance)) = false := by
  classical
  simp [noWaitFlowShopFixedProcessorsDec, NoWaitFlowShopFixedProcessors.WellFormed,
    NoWaitFlowShopScheduling.WellFormed]

example : noWaitFlowShopFixedProcessorsDec 4
    (bitEncode ((4, [[1, 1, 1, 1]], 0) : NoWaitFlowShopSchedulingInstance)) = false := by
  classical
  simp [noWaitFlowShopFixedProcessorsDec, NoWaitFlowShopFixedProcessors.WellFormed,
    NoWaitFlowShopScheduling.WellFormed]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
      ∀ x, noWaitFlowShopFixedProcessorsDec 4 x ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) :=
  noWaitFlowShopFixedProcessors_mem_NP 4 (by decide)

example : noWaitFlowShopFixedProcessorsDec 6 ∈ Cslib.Complexity.NP :=
  noWaitFlowShopFixedProcessors_mem_NP 6 (by decide)
