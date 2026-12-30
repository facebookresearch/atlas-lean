/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.RealTime.MeasurableJobSchedules

/-!
# Earliest-deadline-first schedules

A measurable preemptive schedule of finitely many jobs on one processor is an
earliest-deadline-first schedule when, at almost every time, as long as some job is active the
processor runs an active job whose deadline is least among the deadlines of the active jobs.

## Main definitions

* `Cslib.Scheduling.RealTime.JobSchedule.IsEDF`: an earliest-deadline-first schedule.

## Implementation notes

The schedule, the completion time of a job and its activity are main's
`Cslib.Scheduling.RealTime.JobSchedule`, `JobSchedule.completion` and `JobSchedule.Active`: a job
completes at the least time at or after its release at which the Lebesgue measure of its
execution times before that time equals its work, and it is active at a nonnegative time when it
has been released and has not completed. Schedules are defined on the whole real line and idle at
negative times, so the condition is imposed at almost every nonnegative real time, for Lebesgue
measure. Ties between equal deadlines are allowed: any active job of least deadline may run. Two
remarks of the page are not part of the definition: an earliest-deadline-first schedule is
work-conserving almost everywhere (the processor is idle only when no job is active), and, for
the jobs of periodic tasks with the deadline of each request at the next request of its task, it
is the deadline-driven algorithm of Liu and Layland, whose discrete-time periodic form is
`CSLibExt.Scheduling.RealTime.EdfFeasibility`.

## References

* [M. Sojka, *Deadline-driven scheduling* (slide 6) (not read; unverified)][sojka2023deadline]
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace Cslib.Scheduling.RealTime.JobSchedule

variable {n : ℕ} {jobs : Fin n → Job}

/-- **Earliest-deadline-first schedules.** Let $\sigma$ be a measurable preemptive schedule, on one
processor, of jobs $J_1, \dots, J_n$, where $J_j = (r_j, e_j, d_j)$ has release time $r_j$,
required work $e_j$ and deadline $d_j$, and $\sigma(t)$ is the job run at time $t$ or idle. Job
$J_j$ completes at the least time $C_j \ge r_j$ at which the Lebesgue measure of
$\{t < C_j : \sigma(t) = j\}$ equals $e_j$, and never if there is no such time; it is active at a
time $t \ge 0$ if $r_j \le t$ and it has not completed by $t$. The schedule $\sigma$ is an
earliest-deadline-first schedule if, for almost every real time $t \ge 0$ (for Lebesgue measure),
whenever some job is active at $t$, the job $\sigma(t)$ run at $t$ is an active job whose
deadline is at most the deadline of every active job; ties between equal deadlines are allowed.

Source: [M. Sojka, *Deadline-driven scheduling* (slide 6) (not read;
unverified)][sojka2023deadline]. -/
def IsEDF (σ : JobSchedule jobs) : Prop :=
  ∀ᵐ t ∂(volume : Measure ℝ), 0 ≤ t → (∃ j, σ.Active j t.toNNReal) →
    ∃ j, σ.assign t = some j ∧ σ.Active j t.toNNReal ∧
      ∀ k, σ.Active k t.toNNReal → (jobs j).deadline ≤ (jobs k).deadline

end Cslib.Scheduling.RealTime.JobSchedule
