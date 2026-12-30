/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.RealTime.PeriodicTasks
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.FinCases

/-!
# Two examples for the critical instant theorem

This module proves `critical_instant_feasibility_examples`, two examples for three periodic tasks
scheduled by task index: a task set with an overflow at the zero phase vector, and a task set that
is feasible at one phase vector but has an overflow whenever a request of its first task and a
request of its second task are released together.
-/

namespace Cslib.Scheduling.RealTime

-- The priority rule of both examples: task `i` has priority `i`, so a smaller index wins.
private abbrev byIndex : PriorityRule (Fin 3) (Fin 3) := fun i _ ↦ i

-- Task `0` runs in every slot from the release of one of its requests until that request has had
-- its run-time, while its deadline has not passed.
private theorem first_runs (tasks : TaskSet (Fin 3)) {k s : ℕ} (h₁ : release tasks 0 k ≤ s)
    (h₂ : s < release tasks 0 k + (tasks 0).C) (h₃ : s < deadline tasks 0 k) :
    produceSchedule tasks byIndex s = some 0 := by
  -- The request has had at most one slot per slot since its release, so it is still pending.
  have hlive : IsLive tasks (produceSchedule tasks byIndex) 0 k s := by
    refine ⟨h₁, h₃, lt_of_le_of_lt ?_ (show s - release tasks 0 k < (tasks 0).C by omega)⟩
    unfold receivedWork
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    omega
  obtain ⟨hnone, hsome⟩ := produceSchedule_spec tasks byIndex s
  cases h : produceSchedule tasks byIndex s with
  | none => exact absurd ⟨0, k, hlive⟩ (hnone h)
  | some i =>
    obtain ⟨_, -, -, hbest⟩ := hsome i h
    rcases hbest 0 k hlive with hlt | ⟨-, hle⟩
    · exact absurd hlt (Fin.not_lt_zero i)
    · exact congrArg some (le_antisymm hle (Fin.zero_le i))

-- A request with run-time `1`, pending at slot `s` while no request of a smaller-indexed task is,
-- has had its slot by the end of slot `s`.
private theorem served (tasks : TaskSet (Fin 3)) {j : Fin 3} {l s : ℕ} (hC : (tasks j).C = 1)
    (h₁ : release tasks j l ≤ s) (h₂ : s < deadline tasks j l)
    (hfree : ∀ i < j, ∀ l', ¬ IsLive tasks (produceSchedule tasks byIndex) i l' s) :
    1 ≤ receivedWork tasks (produceSchedule tasks byIndex) j l (s + 1) := by
  by_cases hdone : 1 ≤ receivedWork tasks (produceSchedule tasks byIndex) j l s
  · exact hdone.trans (receivedWork_mono tasks _ j l s (s + 1) (Nat.le_succ s))
  have hlive : IsLive tasks (produceSchedule tasks byIndex) j l s := ⟨h₁, h₂, by omega⟩
  obtain ⟨hnone, hsome⟩ := produceSchedule_spec tasks byIndex s
  cases h : produceSchedule tasks byIndex s with
  | none => exact absurd ⟨j, l, hlive⟩ (hnone h)
  | some i =>
    obtain ⟨k, hk, -, hbest⟩ := hsome i h
    obtain rfl : i = j := by
      rcases hbest j l hlive with hlt | ⟨-, hle⟩
      · exact absurd hk (hfree i hlt k)
      · exact le_antisymm hle (not_lt.mp fun hlt => hfree i hlt k hk)
    unfold receivedWork
    exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h₁, by omega⟩, h⟩⟩

-- If a request of task `0`, of run-time `3` and period `6`, is released together with a request of
-- task `1`, of period `3`, task `0` runs in all three slots of the second request's window.
private theorem together_overflow (tasks : TaskSet (Fin 3)) (hC : (tasks 0).C = 3)
    (hT : (tasks 0).T = 6) (hT' : (tasks 1).T = 3) {k l : ℕ}
    (h : release tasks 0 k = release tasks 1 l) :
    RequestOverflow tasks (produceSchedule tasks byIndex) 1 l := by
  have hd₀ : deadline tasks 0 k = release tasks 0 k + (tasks 0).T := by
    simp only [deadline, release, Nat.add_mul, Nat.one_mul]; omega
  have hd₁ : deadline tasks 1 l = release tasks 1 l + (tasks 1).T := by
    simp only [deadline, release, Nat.add_mul, Nat.one_mul]; omega
  unfold RequestOverflow receivedWork
  rw [min_self, Finset.filter_false_of_mem fun s hs => ?_]
  · exact (tasks 1).hC
  rw [Finset.mem_Ico] at hs
  rw [first_runs tasks (k := k) (by omega) (by omega) (by omega)]
  simp

-- The task set `(3, 6, 0), (1, 3, 1), (1, 6, 5)` of the second example.
private def stagger : TaskSet (Fin 3) :=
  ![⟨3, 6, 0, by decide, by decide⟩, ⟨1, 3, 1, by decide, by decide⟩,
    ⟨1, 6, 5, by decide, by decide⟩]

-- Task `0`'s request `m` has had its three slots by slot `6m + 3`.
private theorem stagger_zero_work {m t : ℕ} (ht : 6 * m + 3 ≤ t) :
    3 ≤ receivedWork stagger (produceSchedule stagger byIndex) 0 m t := by
  have hrel : release stagger 0 m = 6 * m := by simp [release, stagger]; omega
  have hdl : deadline stagger 0 m = 6 * m + 6 := by simp [deadline, stagger]; omega
  unfold receivedWork
  refine le_trans ?_ (Finset.card_le_card (s := Finset.Ico (6 * m) (6 * m + 3)) fun s hs => ?_)
  · simp
  rw [Finset.mem_Ico] at hs
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  have hC : (stagger 0).C = 3 := rfl
  exact first_runs stagger (k := m) (by omega) (by omega) (by omega)

-- Task `0` has no pending request in slots `6m + 3` to `6m + 5`.
private theorem stagger_zero_idle {m s : ℕ} (h₁ : 6 * m + 3 ≤ s) (h₂ : s < 6 * m + 6) (l : ℕ) :
    ¬ IsLive stagger (produceSchedule stagger byIndex) 0 l s := by
  rintro ⟨hl₁, hl₂, hl₃⟩
  obtain rfl : l = m := request_window_unique stagger 0 s l m ⟨hl₁, hl₂⟩
    ⟨by simp [release, stagger]; omega, by simp [deadline, stagger]; omega⟩
  have := stagger_zero_work (m := l) h₁
  have hC : (stagger 0).C = 3 := rfl
  omega

-- Task `1`'s requests `2m` and `2m + 1` have their slots `6m + 3` and `6m + 4`.
private theorem stagger_one_work (m : ℕ) :
    1 ≤ receivedWork stagger (produceSchedule stagger byIndex) 1 (2 * m) (6 * m + 4) ∧
      1 ≤ receivedWork stagger (produceSchedule stagger byIndex) 1 (2 * m + 1) (6 * m + 5) := by
  have hfree (s : ℕ) (h₁ : 6 * m + 3 ≤ s) (h₂ : s < 6 * m + 6) :
      ∀ i < (1 : Fin 3), ∀ l', ¬ IsLive stagger (produceSchedule stagger byIndex) i l' s := by
    intro i hi l'
    obtain rfl : i = 0 := by omega
    exact stagger_zero_idle h₁ h₂ l'
  refine ⟨served stagger (s := 6 * m + 3) rfl ?_ ?_ (hfree _ le_rfl (by omega)),
    served stagger (s := 6 * m + 4) rfl ?_ ?_ (hfree _ (by omega) (by omega))⟩ <;>
    simp [release, deadline, stagger] <;> omega

-- Task `1` has no pending request in slot `6m + 5`.
private theorem stagger_one_idle (m l : ℕ) :
    ¬ IsLive stagger (produceSchedule stagger byIndex) 1 l (6 * m + 5) := by
  rintro ⟨hl₁, hl₂, hl₃⟩
  obtain rfl : l = 2 * m + 1 := request_window_unique stagger 1 (6 * m + 5) l (2 * m + 1)
    ⟨hl₁, hl₂⟩ ⟨by simp [release, stagger]; omega, by simp [deadline, stagger]; omega⟩
  have := (stagger_one_work m).2
  have hC : (stagger 1).C = 1 := rfl
  omega

-- The schedule of the second example is feasible.
private theorem stagger_feasible : Feasible stagger (produceSchedule stagger byIndex) := by
  intro i k
  rw [RequestOverflow, not_lt]
  fin_cases i
  · exact stagger_zero_work (by simp [deadline, stagger]; omega)
  · obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
    · refine (stagger_one_work m).1.trans (receivedWork_mono _ _ _ _ _ _ ?_)
      simp [deadline, stagger]; omega
    · refine (stagger_one_work m).2.trans (receivedWork_mono _ _ _ _ _ _ ?_)
      simp [deadline, stagger]; omega
  · have hfree : ∀ i < (2 : Fin 3), ∀ l', ¬ IsLive stagger (produceSchedule stagger byIndex) i l'
        (6 * k + 5) := by
      intro i hi l'
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact stagger_zero_idle (m := k) (by omega) (by omega) l'
      · exact stagger_one_idle k l'
    refine (served stagger (s := 6 * k + 5) rfl ?_ ?_ hfree).trans
      (receivedWork_mono _ _ _ _ _ _ ?_) <;>
      simp [release, deadline, stagger] <;> omega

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
public theorem critical_instant_feasibility_examples :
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
        RequestOverflow (B φ) (produceSchedule (B φ) rule) 1 l := by
  intro rule A B B₀
  refine ⟨by decide, ?_, ?_, stagger_feasible,
    fun φ k l h => together_overflow (B φ) rfl rfl rfl h⟩
  · rw [responseTime_of_fulfilled A _ 2 0 4 (by decide) (by decide)]
    rfl
  · rw [responseTime_of_fulfilled A _ 2 1 10 (by decide) (by decide)]
    rfl

end Cslib.Scheduling.RealTime
