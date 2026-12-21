/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.SingleMachine.Preemptive
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for preemptive single-machine SRPT

Concrete deciding checks over small `Fin` job families: service counting
on a written schedule, the classic preemption trace, tie-breaking by least
index, release gating, idling, and the `srpt_optimal` statement shape.
Completion-time and total-flow values are also pinned on the preemption pair.
-/

namespace CSLibExtTest.Scheduling.SingleMachine.Preemptive

open Cslib.Scheduling.SingleMachine.Preemptive

/-- Classic preemption pair: job 0 long from release 0, job 1 short at 1. -/
def jobsPreempt : Fin 2 → Job
  | 0 => ⟨0, 3, by decide⟩
  | 1 => ⟨1, 1, by decide⟩

/-- Written schedule: job 0 at slot 0, job 1 at slot 1, idle after. -/
def schedWritten : Nat → Option (Fin 2)
  | 0 => some 0
  | 1 => some 1
  | _ => none

example : servedBefore schedWritten 0 0 = 0 := by decide
example : servedBefore schedWritten 0 1 = 1 := by decide
example : servedBefore schedWritten 1 1 = 0 := by decide
example : servedBefore schedWritten 1 2 = 1 := by decide
example : servedBefore schedWritten 0 5 = 1 := by decide
example : remaining jobsPreempt schedWritten 0 0 = 3 := by decide
example : remaining jobsPreempt schedWritten 0 1 = 2 := by decide
example : remaining jobsPreempt schedWritten 1 2 = 0 := by decide

example : srptSchedule jobsPreempt 0 = some 0 := by decide
example : srptSchedule jobsPreempt 1 = some 1 := by decide
example : srptSchedule jobsPreempt 2 = some 0 := by decide
example : srptSchedule jobsPreempt 3 = some 0 := by decide
example : srptSchedule jobsPreempt 4 = none := by decide

/-- Three-way tie: identical releases and processing times. -/
def jobsTie : Fin 3 → Job
  | 0 => ⟨0, 2, by decide⟩
  | 1 => ⟨0, 2, by decide⟩
  | 2 => ⟨0, 2, by decide⟩

example : srptSchedule jobsTie 0 = some 0 := by decide
example : srptSchedule jobsTie 2 = some 1 := by decide

/-- Release gating: short job 1 arrives at slot 3, after job 0 starts. -/
def jobsGate : Fin 2 → Job
  | 0 => ⟨0, 5, by decide⟩
  | 1 => ⟨3, 1, by decide⟩

example : srptSchedule jobsGate 0 = some 0 := by decide
example : srptSchedule jobsGate 2 = some 0 := by decide
example : srptSchedule jobsGate 3 = some 1 := by decide
example : srptSchedule jobsGate 4 = some 0 := by decide

/-- Idling: nothing released before slot 3. -/
def jobsIdle : Fin 2 → Job
  | 0 => ⟨3, 2, by decide⟩
  | 1 => ⟨4, 1, by decide⟩

example : srptSchedule jobsIdle 0 = none := by decide
example : srptSchedule jobsIdle 2 = none := by decide
example : srptSchedule jobsIdle 3 = some 0 := by decide
example : srptSchedule jobsIdle 4 = some 0 := by decide

/-- Remaining-vs-original separation: job 0 long from 0, job 1 short at 3. -/
def jobsRemain : Fin 2 → Job
  | 0 => ⟨0, 4, by decide⟩
  | 1 => ⟨3, 2, by decide⟩

-- At slot 3 the remaining times are 1 and 2, so SRPT keeps job 0; a
-- least-original-processing rule would switch to job 1 at slot 3.
example : srptSchedule jobsRemain 3 = some 0 := by decide
example : srptSchedule jobsRemain 4 = some 1 := by decide

example (jobs : Fin 2 → Job) :
    ValidSchedule jobs (srptSchedule jobs) ∧
      (∀ j, Completes jobs (srptSchedule jobs) j) ∧
      ∀ sched, ValidSchedule jobs sched → (∀ j, Completes jobs sched j) →
        totalFlowTime jobs (srptSchedule jobs) ≤ totalFlowTime jobs sched :=
  srpt_optimal jobs

example : ValidSchedule jobsPreempt (srptSchedule jobsPreempt) :=
  (srpt_optimal jobsPreempt).1

example (j : Fin 2) : Completes jobsPreempt (srptSchedule jobsPreempt) j :=
  (srpt_optimal jobsPreempt).2.1 j

example (sched : Nat → Option (Fin 2))
    (hvalid : ValidSchedule jobsPreempt sched)
    (hcomp : ∀ j, Completes jobsPreempt sched j) :
    totalFlowTime jobsPreempt (srptSchedule jobsPreempt) ≤
      totalFlowTime jobsPreempt sched :=
  totalFlowTime_srptSchedule_le jobsPreempt sched hvalid hcomp

private theorem completion_srpt_0 :
    completionTime jobsPreempt (srptSchedule jobsPreempt) 0 = 4 := by
  have hcomp : Completes jobsPreempt (srptSchedule jobsPreempt) 0 :=
    srptSchedule_completes jobsPreempt 0
  apply le_antisymm
  · exact (completionTime_le_iff jobsPreempt _ 0 4 hcomp).mpr (by decide)
  · by_contra hc
    have hlt : completionTime jobsPreempt (srptSchedule jobsPreempt) 0 < 4 :=
      lt_of_not_ge hc
    have hspec : (jobsPreempt 0).processing ≤
        servedBefore (srptSchedule jobsPreempt) 0
          (completionTime jobsPreempt (srptSchedule jobsPreempt) 0) :=
      (completionTime_le_iff jobsPreempt _ 0 _ hcomp).mp le_rfl
    have hle : completionTime jobsPreempt (srptSchedule jobsPreempt) 0 ≤ 3 := by
      omega
    have hmono :=
      servedBefore_mono (srptSchedule jobsPreempt) 0 hle
    have h3v : servedBefore (srptSchedule jobsPreempt) 0 3
        = 2 := by decide
    have hproc : (jobsPreempt 0).processing = 3 := by decide
    omega

private theorem completion_srpt_1 :
    completionTime jobsPreempt (srptSchedule jobsPreempt) 1 = 2 := by
  have hcomp : Completes jobsPreempt (srptSchedule jobsPreempt) 1 :=
    srptSchedule_completes jobsPreempt 1
  apply le_antisymm
  · exact (completionTime_le_iff jobsPreempt _ 1 2 hcomp).mpr (by decide)
  · by_contra hc
    have hlt : completionTime jobsPreempt (srptSchedule jobsPreempt) 1 < 2 :=
      lt_of_not_ge hc
    have hspec : (jobsPreempt 1).processing ≤
        servedBefore (srptSchedule jobsPreempt) 1
          (completionTime jobsPreempt (srptSchedule jobsPreempt) 1) :=
      (completionTime_le_iff jobsPreempt _ 1 _ hcomp).mp le_rfl
    have hle : completionTime jobsPreempt (srptSchedule jobsPreempt) 1 ≤ 1 := by
      omega
    have hmono :=
      servedBefore_mono (srptSchedule jobsPreempt) 1 hle
    have h1v : servedBefore (srptSchedule jobsPreempt) 1 1
        = 0 := by decide
    have hproc : (jobsPreempt 1).processing = 1 := by decide
    omega

private theorem schedWritten_only0 (s : Nat)
    (hs : schedWritten s = some (0 : Fin 2)) : s = 0 := by
  cases s with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => exact absurd hs (by decide)
    | succ m =>
      have hnone : schedWritten (Nat.succ (Nat.succ m)) = none := rfl
      rw [hnone] at hs
      exact absurd hs (by decide)

private theorem notcomp_written_0 :
    ¬ Completes jobsPreempt schedWritten 0 := by
  simp only [Completes]
  intro hcon
  obtain ⟨t, ht⟩ := hcon
  have hproc : (jobsPreempt 0).processing = 3 := by decide
  have hcard : ((Finset.range t).filter
      (fun s => schedWritten s = some (0 : Fin 2))).card ≤ 1 := by
    have hsub : (Finset.range t).filter
          (fun s => schedWritten s = some (0 : Fin 2)) ⊆ {0} := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_range,
        Finset.mem_singleton] at hs ⊢
      exact schedWritten_only0 s hs.2
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_singleton] at hle
  simp only [servedBefore] at ht
  omega

private theorem completion_written_0 :
    completionTime jobsPreempt schedWritten 0 = 0 := by
  have hnc : ¬ Completes jobsPreempt schedWritten 0 := notcomp_written_0
  simp only [Completes] at hnc
  simp only [completionTime, dite_eq_right hnc]

private theorem completion_written_1 :
    completionTime jobsPreempt schedWritten 1 = 2 := by
  have hcomp : Completes jobsPreempt schedWritten 1 := ⟨2, by decide⟩
  apply le_antisymm
  · exact (completionTime_le_iff jobsPreempt _ 1 2 hcomp).mpr (by decide)
  · by_contra hc
    have hlt : completionTime jobsPreempt schedWritten 1 < 2 :=
      lt_of_not_ge hc
    have hspec : (jobsPreempt 1).processing ≤
        servedBefore schedWritten 1
          (completionTime jobsPreempt schedWritten 1) :=
      (completionTime_le_iff jobsPreempt _ 1 _ hcomp).mp le_rfl
    have hle : completionTime jobsPreempt schedWritten 1 ≤ 1 := by omega
    have hmono := servedBefore_mono schedWritten 1 hle
    have h1v : servedBefore schedWritten 1 1 = 0 := by decide
    have hproc : (jobsPreempt 1).processing = 1 := by decide
    omega

private theorem totalFlow_srpt :
    totalFlowTime jobsPreempt (srptSchedule jobsPreempt) = 5 := by
  have r0 : (jobsPreempt 0).release = 0 := by decide
  have r1 : (jobsPreempt 1).release = 1 := by decide
  have hfin : (4 - 0) + (2 - 1) = 5 := rfl
  simp only [totalFlowTime, Fin.sum_univ_two,
    completion_srpt_0, completion_srpt_1, r0, r1, hfin]

private theorem totalFlow_written :
    totalFlowTime jobsPreempt schedWritten = 1 := by
  have r0 : (jobsPreempt 0).release = 0 := by decide
  have r1 : (jobsPreempt 1).release = 1 := by decide
  have hfin : (0 - 0) + (2 - 1) = 1 := rfl
  simp only [totalFlowTime, Fin.sum_univ_two,
    completion_written_0, completion_written_1, r0, r1, hfin]

example : completionTime jobsPreempt (srptSchedule jobsPreempt) 0 = 4 :=
  completion_srpt_0

example : completionTime jobsPreempt (srptSchedule jobsPreempt) 1 = 2 :=
  completion_srpt_1

example : totalFlowTime jobsPreempt (srptSchedule jobsPreempt) = 5 :=
  totalFlow_srpt

example : completionTime jobsPreempt schedWritten 0 = 0 :=
  completion_written_0

example : completionTime jobsPreempt schedWritten 1 = 2 :=
  completion_written_1

example : ¬ Completes jobsPreempt schedWritten 0 :=
  notcomp_written_0

example : totalFlowTime jobsPreempt schedWritten = 1 :=
  totalFlow_written

end CSLibExtTest.Scheduling.SingleMachine.Preemptive
