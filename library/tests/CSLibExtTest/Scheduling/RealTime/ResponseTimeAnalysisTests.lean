/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.RealTime.ResponseTimeAnalysis
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for response-time analysis

Each example uses a finite family of periodic tasks with positive integer run-times and
periods on one preemptive processor. Priorities are fixed by the distinct task indices,
smallest first. Phases are natural numbers, zero where specified. A request still unfinished
at the next release is dropped. The examples `late` and `triple` use the cost and period
pairs from the ATLAS page *Response-time analysis for fixed-priority periodic tasks*.
-/

namespace Cslib.Scheduling.RealTime

open Finset

private def priority {n : ℕ} : PriorityRule (Fin n) (Fin n) := fun i _ ↦ i

private def pair (φ : Fin 2 → ℕ) : TaskSet (Fin 2) := fun i ↦
  ⟨2, if i = 0 then 4 else 6, φ i, by decide, by split <;> decide⟩

-- Both 4 and 6 are fixed points for the second task. Use 6 to prove feasibility,
-- then recover 4 as the maximum response, including its attainment.
example : IsGreatest {s | ∃ φ k, responseTime (pair φ) (produceSchedule (pair φ) priority) 1 k =
    some s} 4 := by
  have test := fixed_priority_response_time_analysis (pair fun _ ↦ 0) priority
    (fun _ _ _ ↦ rfl) (fun _ _ h ↦ h)
  have ok : ∀ φ, Feasible (pair φ) (produceSchedule (pair φ) priority) := by
    apply test.1.mpr
    intro i
    fin_cases i
    · exact ⟨2, by decide⟩
    · exact ⟨6, by decide⟩
  obtain ⟨r, least, largest⟩ := test.2 ok 1
  have le : r ≤ 4 := least.2 ⟨by decide, by decide⟩
  have lower : ∀ s < 4, responseTimeDemand (pair fun _ ↦ 0) priority 1 s ≠ s := by decide
  have ge : 4 ≤ r := le_of_not_gt fun h ↦ lower r h least.1.2
  rwa [le_antisymm le ge] at largest

private def late : TaskSet (Fin 2) :=
  ![⟨2, 3, 0, by decide, by decide⟩, ⟨2, 4, 0, by decide, by decide⟩]

-- A least fixed point beyond the deadline is not a completion time.
example : IsLeast {s | 0 < s ∧ responseTimeDemand late priority 1 s = s} 6 ∧
    RequestOverflow late (produceSchedule late priority) 1 0 ∧
    responseTime late (produceSchedule late priority) 1 0 = none := by
  have lower : ∀ s < 6, responseTimeDemand late priority 1 s ≠ s := by decide
  have short : RequestOverflow late (produceSchedule late priority) 1 0 := by decide
  refine ⟨⟨⟨by decide, by decide⟩, fun s hs ↦ le_of_not_gt fun h ↦ lower s h hs.2⟩, short, ?_⟩
  unfold responseTime
  refine dite_eq_right ?_
  rintro ⟨t, ht⟩
  rcases le_total t (deadline late 1 0) with h | h
  · exact short.not_ge (ht.trans (receivedWork_mono _ _ _ _ _ _ h))
  · rw [receivedWork_stable_after_deadline _ _ _ _ _ h] at ht
    exact short.not_ge ht

-- The highest-priority task runs without interruption while pending.
private theorem top_window {n : ℕ} [positive : NeZero n] {A : TaskSet (Fin n)} {k t : ℕ}
    (live : IsLive A (produceSchedule A priority) 0 k t) :
    release A 0 k ≤ t ∧ t < release A 0 k + (A 0).C := by
  have runs : ∀ s ∈ Ico (release A 0 k) t, produceSchedule A priority s = some 0 := by
    intro s hs
    obtain ⟨lo, hi⟩ := mem_Ico.mp hs
    have pending : IsLive A (produceSchedule A priority) 0 k s :=
      ⟨lo, hi.trans live.2.1, (receivedWork_mono _ _ _ _ _ _ hi.le).trans_lt live.2.2⟩
    cases run : produceSchedule A priority s with
    | none => exact ((produceSchedule_spec A priority s).1 run ⟨0, k, pending⟩).elim
    | some j =>
      obtain ⟨_, _, _, best⟩ := (produceSchedule_spec A priority s).2 j run
      exact congrArg some ((best 0 k pending).resolve_left (Fin.not_lt_zero j)).1
  have h := live.2.2
  rw [receivedWork, min_eq_left live.2.1.le, filter_true_of_mem runs, Nat.card_Ico] at h
  exact ⟨live.1, by omega⟩

-- In the late pair, no request of the first task overflows.
example (k : ℕ) : ¬ RequestOverflow late (produceSchedule late priority) 0 k := by
  intro miss
  let t := release late 0 k + (late 0).C
  have ht : t < deadline late 0 k := by simp [t, release, deadline, late, Nat.succ_mul]
  have live : IsLive late (produceSchedule late priority) 0 k t :=
    ⟨Nat.le_add_right .., ht, (receivedWork_mono _ _ _ _ _ _ ht.le).trans_lt miss⟩
  exact (lt_irrefl t) (top_window live).2

private def triple (φ : Fin 3 → ℕ) : TaskSet (Fin 3) :=
  ![⟨2, 5, φ 0, by decide, by decide⟩, ⟨1, 2, φ 1, by decide, by decide⟩,
    ⟨1, 6, φ 2, by decide, by decide⟩]

-- No fixed point by the deadline for either lower task. The second task can overflow.
example :
    let A := triple fun _ ↦ 0
    responseTimeDemand A priority 2 5 = 6 ∧ responseTimeDemand A priority 2 6 = 8 ∧
      (∀ s ≤ 6, responseTimeDemand A priority 2 s ≠ s) ∧
      (∀ s ≤ 2, responseTimeDemand A priority 1 s ≠ s) ∧
      RequestOverflow A (produceSchedule A priority) 1 0 := by decide

-- A task waiting for its first slot can only be delayed by a smaller index.
private theorem delay {A : TaskSet (Fin 3)} {i : Fin 3} {k t r : ℕ}
    (lo : release A i k ≤ t) (hi : t < min r (deadline A i k))
    (waits : receivedWork A (produceSchedule A priority) i k r = 0) :
    ∃ j < i, ∃ l, IsLive A (produceSchedule A priority) j l t := by
  have live : IsLive A (produceSchedule A priority) i k t := by
    obtain ⟨hr, hd⟩ := lt_min_iff.mp hi
    exact ⟨lo, hd, (receivedWork_mono _ _ _ _ _ _ hr.le).trans_lt (waits.symm ▸ (A i).hC)⟩
  obtain ⟨idle, run⟩ := produceSchedule_spec A priority t
  cases hs : produceSchedule A priority t with
  | none => exact (idle hs ⟨i, k, live⟩).elim
  | some j =>
    obtain ⟨l, hj, _, best⟩ := run j hs
    rcases best i k live with lt | ⟨eq, _⟩
    · exact ⟨j, lt, l, hj⟩
    have pos : 0 < receivedWork A (produceSchedule A priority) i k r :=
      card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_Ico.mpr ⟨lo, hi⟩, hs.trans (congrArg some eq)⟩⟩
    exact (pos.ne' waits).elim

-- In the triple the third task never overflows, even with arbitrary phases. At every other
-- slot the second task cannot be newly released. If it runs there, it was delayed by the top
-- task one slot earlier. Three such slots cannot all lie within two slots of top releases.
example (φ : Fin 3 → ℕ) (k : ℕ) :
    ¬ RequestOverflow (triple φ) (produceSchedule (triple φ) priority) 2 k := by
  intro miss
  let A := triple φ
  let a := release A 2 k
  have near (t : ℕ) (lo : a ≤ t) (hi : t < a + 6) (parity : t % 2 ≠ φ 1 % 2) :
      ∃ n, φ 0 + n * 5 ≤ t ∧ t ≤ φ 0 + n * 5 + 2 := by
    have endTime : deadline A 2 k = a + 6 := by
      simp [deadline, a, release, Nat.succ_mul, Nat.add_assoc, A, triple]
    obtain ⟨j, hj, l, live⟩ := delay (A := A) (i := 2) (k := k) (r := deadline A 2 k) lo
      (by rw [min_self, endTime]; exact hi) (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ miss))
    fin_cases j
    · obtain ⟨left, right⟩ := top_window live
      exact ⟨l, left, right.le⟩
    · have rel := live.1
      change φ 1 + l * 2 ≤ t at rel
      have prev : release A 1 l < t := by change φ 1 + l * 2 < t; omega
      obtain ⟨m, hm, n, earlier⟩ := delay (A := A) (i := 1) (k := l) (r := t) (t := t - 1)
        (by omega) (lt_min (by omega) (lt_trans (by omega) live.2.1))
        (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ live.2.2))
      obtain rfl : m = 0 := by omega
      obtain ⟨left, right⟩ := top_window earlier
      refine ⟨n, left.trans (Nat.sub_le ..), ?_⟩
      change t - 1 < φ 0 + n * 5 + 2 at right
      omega
    · exact (lt_irrefl _ hj).elim
  obtain ⟨s, start, stop, parity⟩ : ∃ s, a ≤ s ∧ s ≤ a + 1 ∧ s % 2 ≠ φ 1 % 2 := by
    by_cases h : a % 2 = φ 1 % 2
    · exact ⟨a + 1, by omega⟩
    · exact ⟨a, by omega⟩
  obtain ⟨x, hx, hx'⟩ := near s start (by omega) parity
  obtain ⟨y, hy, hy'⟩ := near (s + 2) (by omega) (by omega) (by omega)
  obtain ⟨z, hz, hz'⟩ := near (s + 4) (by omega) (by omega) (by omega)
  omega

end Cslib.Scheduling.RealTime
