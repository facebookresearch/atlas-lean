/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.RealTime.CriticalInstantExamples

/-!
# Tests for the two examples of the critical instant theorem

The examples of `critical_instant_feasibility_examples` on concrete instances: the schedule of the
second task set repeats the pattern `0, 0, 0, 1, 1, 2`, and the overflow claim of the second
example at two phase vectors.
-/

namespace Cslib.Scheduling.RealTime.Tests

open Cslib.Scheduling.RealTime

-- The second task set, with the phases `0, 1, 5` of the second example.
example :
    let tasks : TaskSet (Fin 3) :=
      ![⟨3, 6, 0, by decide, by decide⟩, ⟨1, 3, 1, by decide, by decide⟩,
        ⟨1, 6, 5, by decide, by decide⟩]
    (List.range 12).map (produceSchedule tasks (fun i _ ↦ i : PriorityRule (Fin 3) (Fin 3))) =
      [some 0, some 0, some 0, some 1, some 1, some 2,
        some 0, some 0, some 0, some 1, some 1, some 2] := by
  decide

-- With all phases `0`, the first requests of the first two tasks are released together, so the
-- second task's first request overflows.
example :
    let tasks : TaskSet (Fin 3) :=
      ![⟨3, 6, 0, by decide, by decide⟩, ⟨1, 3, 0, by decide, by decide⟩,
        ⟨1, 6, 0, by decide, by decide⟩]
    RequestOverflow tasks
      (produceSchedule tasks (fun i _ ↦ i : PriorityRule (Fin 3) (Fin 3))) 1 0 :=
  critical_instant_feasibility_examples.2.2.2.2 ![0, 0, 0] 0 0 rfl

-- With phases `3, 0, 0`, request `1` of the second task is released with the first task's first
-- request, at slot `3`, and overflows; the same follows by computing the schedule.
example :
    let tasks : TaskSet (Fin 3) :=
      ![⟨3, 6, 3, by decide, by decide⟩, ⟨1, 3, 0, by decide, by decide⟩,
        ⟨1, 6, 0, by decide, by decide⟩]
    RequestOverflow tasks
      (produceSchedule tasks (fun i _ ↦ i : PriorityRule (Fin 3) (Fin 3))) 1 1 :=
  critical_instant_feasibility_examples.2.2.2.2 ![3, 0, 0] 0 1 rfl

example :
    let tasks : TaskSet (Fin 3) :=
      ![⟨3, 6, 3, by decide, by decide⟩, ⟨1, 3, 0, by decide, by decide⟩,
        ⟨1, 6, 0, by decide, by decide⟩]
    RequestOverflow tasks
      (produceSchedule tasks (fun i _ ↦ i : PriorityRule (Fin 3) (Fin 3))) 1 1 := by
  decide

end Cslib.Scheduling.RealTime.Tests
