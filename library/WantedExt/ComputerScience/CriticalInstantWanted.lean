/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Scheduling.RealTime.PeriodicTasks
public import Mathlib.Data.Fin.VecNotation

/-!
# Feasibility examples for the critical instant theorem

`CSLibExt.Scheduling.RealTime.CriticalInstant` proves `critical_instant_theorem`.
The two feasibility examples in `critical_instant_feasibility_examples` remain wanted below.
-/

namespace Cslib.Scheduling.RealTime

/-- Two examples distinguishing feasibility for every phase vector from feasibility at a
single phase vector. Priorities are fixed in the listed order, highest first, and a task triple
is (run-time, period, phase).

1. For $(2,5,0),(1,2,0),(1,5,0)$ the second task's first request overflows, and the third task's
   requests at times $0$ and $5$ have response times $4$ and $5$, respectively.
2. For $(3,6,0),(1,3,1),(1,6,5)$ the schedule is feasible. Keeping the run-times and periods
   and varying all three phases, whenever a request of the first task is released together
   with a request of the second task, that second-task request overflows.

Liu and Layland do not prove these two examples; they are calculations in the dropping
slot model rather than examples from the continuous-time source. -/
public theorem_wanted critical_instant_feasibility_examples :
    let rule : PriorityRule (Fin 3) (Fin 3) := fun i _ ↦ i
    let A : TaskSet (Fin 3) :=
      ![⟨2, 5, 0, by decide, by decide⟩, ⟨1, 2, 0, by decide, by decide⟩,
        ⟨1, 5, 0, by decide, by decide⟩]
    let B : (Fin 3 → ℕ) → TaskSet (Fin 3) := fun φ ↦
      ![⟨3, 6, φ 0, by decide, by decide⟩, ⟨1, 3, φ 1, by decide, by decide⟩,
        ⟨1, 6, φ 2, by decide, by decide⟩]
    let B₀ := B ![0, 1, 5]
    RequestOverflow A (produceSchedule A rule) 1 0 ∧
      responseTime A (produceSchedule A rule) 2 0 = some 4 ∧
      responseTime A (produceSchedule A rule) 2 1 = some 5 ∧
      Feasible B₀ (produceSchedule B₀ rule) ∧
      ∀ φ k l, release (B φ) 0 k = release (B φ) 1 l →
        RequestOverflow (B φ) (produceSchedule (B φ) rule) 1 l

end Cslib.Scheduling.RealTime
