/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.RealTime.HyperbolicBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for the rate-monotonic hyperbolic bound

The processor schedules independent periodic tasks by shortest period, breaking ties by least
index. Check two unit-cost tasks at arbitrary natural phases, with periods three and two
(product exactly two) or both three. Also apply the utilization comparison to a single task
with cost and period five and phase seven, and to the empty family.
-/

namespace Cslib.Scheduling.RealTime

-- The product is exactly two. The period-three task has the smaller index but lower priority.
private def pair (φ : Fin 2 → ℕ) : TaskSet (Fin 2) := fun i ↦
  ⟨1, if i = 0 then 3 else 2, φ i, by decide, by split <;> decide⟩

example (φ : Fin 2 → ℕ) :
    Feasible (pair φ) (produceSchedule (pair φ) (fun i _ ↦ if i = 0 then 3 else 2)) := by
  apply (rate_monotonic_hyperbolic_bound (pair fun _ ↦ 0)).1 _ φ
  norm_num [Fin.prod_univ_two, pair]

-- Period ties are resolved by the model's default index order.
example (φ : Fin 2 → ℕ) :
    let A : TaskSet (Fin 2) := fun i ↦ ⟨1, 3, φ i, by decide, by decide⟩
    Feasible A (produceSchedule A (fun _ _ ↦ 3)) := by
  intro A
  apply (rate_monotonic_hyperbolic_bound A).1 _ φ
  norm_num [Fin.prod_univ_two, A]

example :
    let A : TaskSet (Fin 1) := fun _ ↦ ⟨5, 5, 7, by decide, by decide⟩
    Feasible A (produceSchedule A (fun _ _ ↦ 5)) := by
  intro A
  have h := rate_monotonic_hyperbolic_bound A
  obtain ⟨hp, ht⟩ := h.2 (by norm_num [utilization, A])
  exact h.1 (hp.trans ht) (fun _ ↦ 7)

example (A : TaskSet (Fin 0)) :
    (∏ i, ((A i).C / ((A i).T : ℝ) + 1)) ≤ 2 := by
  obtain ⟨hp, ht⟩ := (rate_monotonic_hyperbolic_bound A).2 (by simp [utilization])
  exact hp.trans ht

end Cslib.Scheduling.RealTime
