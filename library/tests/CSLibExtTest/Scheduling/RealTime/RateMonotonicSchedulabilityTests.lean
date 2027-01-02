/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.RealTime.CriticalInstant
import CSLibExt.Scheduling.RealTime.RateMonotonicSchedulability
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the exact rate-monotonic schedulability test

Pairs of tasks `(run-time, period)`: one that passes only at a scheduling point before its deadline,
one with utilization `1`, one that fails, two with equal periods, and one that shows why the periods
must be sorted.
-/

namespace Cslib.Scheduling.RealTime.Tests

open Finset

private def pair (C₀ T₀ C₁ T₁ : ℕ) (h : 1 ≤ C₀ ∧ 1 ≤ T₀ ∧ 1 ≤ C₁ ∧ 1 ≤ T₁) : TaskSet (Fin 2) :=
  ![⟨C₀, T₀, 0, h.1, h.2.1⟩, ⟨C₁, T₁, 0, h.2.2.1, h.2.2.2⟩]

-- Every request of the two tasks meets its deadline, whatever the phases.
private def Schedulable (A : TaskSet (Fin 2)) : Prop :=
  ∀ φ : Fin 2 → ℕ,
    let phased : TaskSet (Fin 2) := fun i ↦ { A i with phase := φ i }
    Feasible phased (produceSchedule phased fun i _ ↦ (phased i).T)

-- The sum of the test for task `i` at the time `w`.
private def load (A : TaskSet (Fin 2)) (i : Fin 2) (w : ℚ) : ℚ :=
  ∑ j ∈ Iic i, ((A j).C : ℚ) / w * ⌈w / (A j).T⌉

private theorem load_zero (A : TaskSet (Fin 2)) (w : ℚ) :
    load A 0 w = (A 0).C / w * ⌈w / (A 0).T⌉ := by
  rw [load, show Iic (0 : Fin 2) = {0} by decide, sum_singleton]

private theorem load_one (A : TaskSet (Fin 2)) (w : ℚ) :
    load A 1 w = (A 0).C / w * ⌈w / (A 0).T⌉ + (A 1).C / w * ⌈w / (A 1).T⌉ := by
  rw [load, show Iic (1 : Fin 2) = {0, 1} by decide, sum_pair (by decide)]

-- The test for two tasks sorted by period: some point of each task has load at most `1`.
private theorem schedulable_iff (A : TaskSet (Fin 2)) (sorted : (A 0).T ≤ (A 1).T) :
    Schedulable A ↔
      ∀ i, ∃ p ∈ schedulingPoints A i, load A i (p.2 * (A p.1).T) ≤ 1 := by
  have mono : Monotone fun i ↦ (A i).T := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact sorted | exact absurd hij (by decide)
  have test := exact_rate_monotonic_schedulability_test A mono
  simp only [inf'_le_iff] at test
  exact test

-- `(2, 4), (2, 5)`: the second task passes at time `4`, although its load at its deadline `5`
-- exceeds `1`.
private def early : TaskSet (Fin 2) := pair 2 4 2 5 (by decide)

example : schedulingPoints early 1 = {⟨0, 1⟩, ⟨1, 1⟩} := by decide

example : load early 1 4 = 1 ∧ load early 1 5 = 6 / 5 := by
  constructor <;> norm_num [load_one, early, pair]

example : Schedulable early := by
  refine (schedulable_iff early (by decide)).mpr fun i ↦ ?_
  fin_cases i
  · exact ⟨⟨0, 1⟩, by decide, by norm_num [load_zero, early, pair]⟩
  · exact ⟨⟨0, 1⟩, by decide, by norm_num [load_one, early, pair]⟩

-- The schedule itself agrees: both first requests are served in time when made together.
example : ∀ i, ¬ RequestOverflow early (produceSchedule early fun i _ ↦ (early i).T) i 0 := by
  decide

-- `(1, 2), (2, 4)` has utilization `1`: the first task's request at time `4` does not count in the
-- load at `4`.
private def full : TaskSet (Fin 2) := pair 1 2 2 4 (by decide)

example : schedulingPoints full 1 = {⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 1⟩} := by decide

example : Schedulable full := by
  refine (schedulable_iff full (by decide)).mpr fun i ↦ ?_
  fin_cases i
  · exact ⟨⟨0, 1⟩, by decide, by norm_num [load_zero, full, pair]⟩
  · exact ⟨⟨0, 2⟩, by decide, by norm_num [load_one, full, pair]⟩

-- The demand in `[0, 4)` is two requests of the first task and one of the second.
example :
    ((∑ j ∈ Iic 1, (full j).C *
      {m | release (fun j ↦ { full j with phase := 0 }) j m < 4}.ncard : ℕ) : ℚ) / (4 : ℕ) = 1 := by
  rw [← sum_ceil_eq_demand_div]
  exact (load_one full (4 : ℕ)).trans (by norm_num [full, pair])

-- `(2, 4), (3, 5)` fails at both points of the second task, and its first request overflows when
-- both tasks are first requested at time `0`.
private def heavy : TaskSet (Fin 2) := pair 2 4 3 5 (by decide)

example : ¬ Schedulable heavy := by
  rw [schedulable_iff heavy (by decide)]
  intro points
  obtain ⟨p, hp, le⟩ := points 1
  rw [show schedulingPoints heavy 1 = {⟨0, 1⟩, ⟨1, 1⟩} by decide, mem_insert, mem_singleton] at hp
  obtain rfl | rfl := hp <;> norm_num [load_one, heavy, pair] at le

example : RequestOverflow heavy (produceSchedule heavy fun i _ ↦ (heavy i).T) 1 0 := by decide

-- Equal periods: `(1, 2), (1, 2)` passes, and the more urgent task is the one of least index.
private def tied : TaskSet (Fin 2) := pair 1 2 1 2 (by decide)

example : Schedulable tied := by
  refine (schedulable_iff tied le_rfl).mpr fun i ↦ ?_
  fin_cases i
  · exact ⟨⟨0, 1⟩, by decide, by norm_num [load_zero, tied, pair]⟩
  · exact ⟨⟨1, 1⟩, by decide, by norm_num [load_one, tied, pair]⟩

example : (List.range 4).map (produceSchedule tied fun i _ ↦ (tied i).T) =
    [some 0, some 1, some 0, some 1] := by decide

-- The periods must be sorted: `(2, 5), (1, 2)` meets all deadlines, but the second task, now the
-- more urgent one, has no scheduling point with load at most `1`.
private def unsorted : TaskSet (Fin 2) := pair 2 5 1 2 (by decide)

example : Schedulable unsorted ∧
    ¬ ∃ p ∈ schedulingPoints unsorted 1, load unsorted 1 (p.2 * (unsorted p.1).T) ≤ 1 := by
  constructor
  · refine (critical_instant_theorem unsorted (fun i _ ↦ (unsorted i).T) fun _ _ _ ↦ rfl).2 ?_
    intro i
    fin_cases i <;> decide
  · rintro ⟨p, hp, le⟩
    rw [show schedulingPoints unsorted 1 = {⟨1, 1⟩} by decide, mem_singleton] at hp
    obtain rfl := hp
    norm_num [load_one, unsorted, pair] at le

end Cslib.Scheduling.RealTime.Tests
