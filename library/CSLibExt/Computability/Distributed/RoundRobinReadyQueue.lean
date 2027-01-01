/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.PNat.Defs
public import Mathlib.Basic.Real.Basic

/-!
# Round-robin scheduling of a ready queue

Each entry consists of a job label and its remaining work in timer intervals. The queue
starts with all jobs ready. This discrete model has no arrivals, blocking, or switching
costs. Each turn grants the same quantum, but the job may finish before using it all.
The duration of a timer interval can be any positive real number.
-/

@[expose] public section

namespace Cslib.Distributed.RoundRobin

variable {α : Type*} (q : ℕ+)

/-- The ready queue after the head job's turn. If its demand exceeds the positive quantum
`q`, the job rejoins the tail with its remaining ticks. Otherwise it leaves the queue. -/
def afterTurn (job : α × ℕ+) (rest : List (α × ℕ+)) : List (α × ℕ+) :=
  if h : q.val < job.2.val then
    rest ++ [(job.1, ⟨job.2.val - q.val, Nat.sub_pos_of_lt h⟩)]
  else rest

private theorem ticks_afterTurn (job : α × ℕ+) (rest : List (α × ℕ+)) (keep : α → Bool) :
    (if keep job.1 then min q.val job.2.val else 0) +
      ((afterTurn q job rest).map fun j => if keep j.1 then j.2.val else 0).sum =
    (if keep job.1 then job.2.val else 0) +
      (rest.map fun j => if keep j.1 then j.2.val else 0).sum := by
  unfold afterTurn
  by_cases h : q.val < job.2.val
  · rw [dite_eq_left h]
    by_cases hk : keep job.1 <;> simp [hk, min_eq_left h.le]
    omega
  · rw [dite_eq_right h, min_eq_right (not_lt.mp h)]

/-- Round-robin service of a finite ready queue. The processor visits the jobs in turn
with the same positive whole number `q` of timer intervals per quantum until the queue is
empty. Each output pair records a label and the number of intervals actually used. In this
discrete model a job's demand is a positive number of ticks and its final turn uses only
the ticks still needed.

Source: [R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, *Operating Systems: Three Easy Pieces*
(version 1.10, Chapter 7, §7.7, pp. 7–8, first paragraph and Figure 7.7)][arpacidusseau2023ostep]
(not read; unverified). -/
def slots : List (α × ℕ+) → List (α × ℕ)
  | [] => []
  | job :: rest => (job.1, min q.val job.2.val) :: slots (afterTurn q job rest)
termination_by jobs => (jobs.map fun j => j.2.val).sum
decreasing_by
  have h := ticks_afterTurn q job rest (fun _ => true)
  simp only [↓reduceIte, List.map_cons, List.sum_cons] at h ⊢
  have hpos := lt_min q.pos job.2.pos
  omega

/-- For any selection of job labels, the ticks used in all their turns sum to the work
they requested. Selecting all labels gives conservation of total service. -/
theorem sum_slot_ticks (jobs : List (α × ℕ+)) (keep : α → Bool) :
    ((slots q jobs).map fun s => if keep s.1 then s.2 else 0).sum =
      (jobs.map fun j => if keep j.1 then j.2.val else 0).sum := by
  induction jobs using slots.induct q with
  | case1 => simp [slots]
  | case2 job rest ih =>
    rw [slots, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    exact ticks_afterTurn q job rest keep

/-- Each turn of the round-robin schedule uses at least one tick and at most `q` ticks. -/
theorem slot_ticks_bounds (jobs : List (α × ℕ+)) :
    ∀ s ∈ slots q jobs, 0 < s.2 ∧ s.2 ≤ q.val := by
  induction jobs using slots.induct q with
  | case1 => simp [slots]
  | case2 job rest ih =>
    intro s hs
    rw [slots] at hs
    rcases List.mem_cons.mp hs with rfl | h
    · exact ⟨lt_min q.pos job.2.pos, min_le_left _ _⟩
    exact ih _ h

/-- The job labels after a turn are a one-place `List.rotate` of the original labels
if the head job is unfinished, and the remaining labels otherwise. This uses
`List.rotate_cons_succ` for the fixed-order rotation. -/
theorem map_fst_afterTurn (job : α × ℕ+) (rest : List (α × ℕ+)) :
    (afterTurn q job rest).map Prod.fst =
      if q.val < job.2.val then ((job :: rest).map Prod.fst).rotate 1
      else rest.map Prod.fst := by
  by_cases h : q.val < job.2.val <;> simp [afterTurn, h]

/-- For any positive real time between successive timer interrupts, record the job label,
the duration granted and the duration used on each turn, in service order. The grant spans
the same positive integer `q` of timer intervals on every turn.

Source: [R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, *Operating Systems: Three Easy Pieces*
(version 1.10, Chapter 7, §7.7, pp. 7–8, first paragraph and Figure 7.7)][arpacidusseau2023ostep]
(not read; unverified). -/
noncomputable def schedule (period : {t : ℝ // 0 < t}) (jobs : List (α × ℕ+)) :
    List (α × ℝ × ℝ) :=
  (slots q jobs).map fun s => (s.1, q.val * period.val, s.2 * period.val)

/-- Every turn grants the fixed quantum of `q` times the positive clock period.
The time used is positive and at most the grant. -/
theorem schedule_bounds (period : {t : ℝ // 0 < t}) (jobs : List (α × ℕ+))
    {j : α} {budget used : ℝ} (h : (j, budget, used) ∈ schedule q period jobs) :
    budget = q.val * period.val ∧ 0 < used ∧ used ≤ budget := by
  obtain ⟨s, hs, he⟩ := List.mem_map.mp h
  obtain ⟨hpos, hle⟩ := slot_ticks_bounds q jobs s hs
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨rfl, mul_pos (Nat.cast_pos.mpr hpos) period.property,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) period.property.le⟩

end Cslib.Distributed.RoundRobin
