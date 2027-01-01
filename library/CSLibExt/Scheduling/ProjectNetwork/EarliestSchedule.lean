/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.ProjectNetwork.JobSplitting
public import Mathlib.Order.Bounds.Defs

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Earliest job schedule and least project finish from the earliest event dates

A job table has jobs `J`, durations `d : J → ℕ` in ticks (zero allowed: a milestone) and a
precedence digraph `G : Digraph J`; its split network (`SplitEvent`, `SplitArc`) is the
activity-on-arc network of `CSLibExt.Scheduling.ProjectNetwork.JobSplitting`. Earliest event
dates are event times `τ` that are a feasible schedule of the split network and are attained:
every event `v` has a walk from the source of duration exactly `τ v`. For a finite acyclic table
`exists_isFeasibleSchedule_eq_sum`, with `finite_splitArc`, `eq_nil_of_isArcWalk_split_self` and
`exists_isArcWalk_source_sink`, provides them, and they put the source at tick `0`.

The earliest job schedule is `fun j => τ (.input j)`. This module proves that each job's output
event is its start plus its duration; that this schedule is precedence-feasible and is the least
precedence-feasible schedule in the pointwise order; that for a finite acyclic table its project
finish is the earliest date of the sink; and that its project finish is the least project finish
of any precedence-feasible schedule. No earliest-date recurrence or longest-path algorithm is
stated; resources are unlimited and there is no calendar, lag or real-valued duration.

Reference: J. E. Kelley Jr. and M. R. Walker, Critical-path planning and scheduling,
*Proceedings of the Eastern Joint Computer Conference*, 1959, pp. 160-173.
-/

namespace Cslib.Scheduling.ProjectNetwork

open MathlibExt.Combinatorics.Graph.ArcNetwork

/-- Suppose `τ` is feasible for the split network of `G` with durations `d` (`hτ`), and a
walk from the source to each event `v` has duration `τ v` (`hwalk`). For any precedence-feasible
start schedule `s` (`hs`), the input and output dates of each job `j : J` are at most its start
and finish under `s`, respectively. -/
private theorem input_output_le_of_feasible {J : Type*} {G : Digraph J} {d : J → ℕ}
    {τ : SplitEvent J → ℕ}
    (hτ : IsFeasibleSchedule (splitTail G) (splitHead G) (splitDuration G d) τ)
    (hwalk : ∀ v, ∃ l, IsArcWalk (splitTail G) (splitHead G) .source v l ∧
      (l.map (splitDuration G d)).sum = τ v)
    {s : J → ℕ} (hs : IsPrecedenceFeasible G d s) (j : J) :
    τ (.input j) ≤ s j ∧ τ (.output j) ≤ s j + d j := by
  -- Cap job times by τ so that its sink date still works, even for infinitely many jobs.
  let σ : SplitEvent J → ℕ
    | .source => 0
    | .sink => τ .sink
    | .input k => min (τ (.input k)) (s k)
    | .output k => min (τ (.output k)) (s k + d k)
  have hσ : IsFeasibleSchedule (splitTail G) (splitHead G) (splitDuration G d) σ := by
    intro e
    cases e with
    | job k =>
      apply le_min
      · exact (Nat.add_le_add_right (min_le_left _ _) _).trans (hτ (.job k))
      · exact Nat.add_le_add_right (min_le_right _ _) _
    | precedence i k h => exact min_le_min (hτ (.precedence i k h)) (hs h)
    | fromSource | sourceSink => exact Nat.zero_le _
    | toSink k h => exact (min_le_left _ _).trans (hτ (.toSink k h))
  have hle (v : SplitEvent J) : τ v ≤ σ v := by
    obtain ⟨l, hwl, hsl⟩ := hwalk v
    rw [← hsl]
    exact (Nat.le_add_left _ _).trans (hσ.add_sum_map_le hwl)
  exact ⟨(hle (.input j)).trans (min_le_right _ _), (hle (.output j)).trans (min_le_right _ _)⟩

/-- Earliest finishes: if `τ` is a feasible event schedule of the split network and every event
`v` has a walk from the source of duration exactly `τ v` (the earliest event dates), then the
output event of every job `j` occurs at its input event plus its duration,
`τ (.output j) = τ (.input j) + d j`. So the finish of job `j` under the earliest job schedule
`fun j => τ (.input j)` is the earliest date of its output event. No finiteness or acyclicity is
assumed. -/
theorem output_eq_input_add {J : Type*} {G : Digraph J} {d : J → ℕ}
    {τ : SplitEvent J → ℕ}
    (hτ : IsFeasibleSchedule (splitTail G) (splitHead G) (splitDuration G d) τ)
    (hwalk : ∀ v, ∃ l, IsArcWalk (splitTail G) (splitHead G) .source v l ∧
      (l.map (splitDuration G d)).sum = τ v)
    (j : J) : τ (.output j) = τ (.input j) + d j := by
  exact le_antisymm (input_output_le_of_feasible hτ hwalk (isPrecedenceFeasible_input hτ) j).2
    (hτ (.job j))

/-- Feasible earliest job schedule: under the earliest event dates `τ` of the split network
(`hτ`, `hwalk`), the start ticks `fun j => τ (.input j)` are the least precedence-feasible start
schedule. They satisfy every precedence constraint, and every precedence-feasible schedule `s`
starts each job `j` no earlier, `τ (.input j) ≤ s j` (the order on start schedules is
pointwise). No finiteness or acyclicity is assumed. -/
theorem isLeast_input {J : Type*} {G : Digraph J} {d : J → ℕ}
    {τ : SplitEvent J → ℕ}
    (hτ : IsFeasibleSchedule (splitTail G) (splitHead G) (splitDuration G d) τ)
    (hwalk : ∀ v, ∃ l, IsArcWalk (splitTail G) (splitHead G) .source v l ∧
      (l.map (splitDuration G d)).sum = τ v) :
    IsLeast {s : J → ℕ | IsPrecedenceFeasible G d s} fun j => τ (.input j) := by
  refine ⟨isPrecedenceFeasible_input hτ, ?_⟩
  intro s hs j
  exact (input_output_le_of_feasible hτ hwalk hs j).1

/-- Project finish transport: for a finite acyclic table, the project finish of the earliest
job schedule `fun j => τ (.input j)` is the earliest date of the sink event of the split
network. Acyclicity is needed: a cyclic part of the table with zero-duration cycles can have
earliest event dates whose job finishes are not bounded by the sink. -/
theorem projectFinish_input_eq_sink {J : Type*} [Fintype J] {G : Digraph J} {d : J → ℕ}
    (hG : G.IsAcyclic) {τ : SplitEvent J → ℕ}
    (hτ : IsFeasibleSchedule (splitTail G) (splitHead G) (splitDuration G d) τ)
    (hwalk : ∀ v, ∃ l, IsArcWalk (splitTail G) (splitHead G) .source v l ∧
      (l.map (splitDuration G d)).sum = τ v) :
    projectFinish d (fun j => τ (.input j)) = τ .sink := by
  apply le_antisymm
  · exact projectFinish_input_le_sink hG hτ
  · obtain ⟨m, hwm, hsm⟩ := hwalk .sink
    have hfeas : IsFeasibleSchedule (splitTail G) (splitHead G) (splitDuration G d)
        (embedSchedule d fun j => τ (.input j)) := isFeasibleSchedule_embedSchedule (isPrecedenceFeasible_input hτ)
    have hb := IsFeasibleSchedule.add_sum_map_le hfeas hwm
    have hb' : (0 : ℕ) + (m.map (splitDuration G d)).sum ≤
        projectFinish d (fun j => τ (.input j)) := hb
    omega

/-- Minimal project finish: under the earliest event dates `τ` of the split network (`hτ`,
`hwalk`), the project finish of the earliest job schedule `fun j => τ (.input j)` is the least
project finish of any precedence-feasible start schedule: it is the project finish of a
precedence-feasible schedule, and no precedence-feasible schedule finishes earlier. No
acyclicity is assumed; `Fintype J` is needed for the project finish. -/
theorem isLeast_projectFinish_input {J : Type*} [Fintype J] {G : Digraph J} {d : J → ℕ}
    {τ : SplitEvent J → ℕ}
    (hτ : IsFeasibleSchedule (splitTail G) (splitHead G) (splitDuration G d) τ)
    (hwalk : ∀ v, ∃ l, IsArcWalk (splitTail G) (splitHead G) .source v l ∧
      (l.map (splitDuration G d)).sum = τ v) :
    IsLeast (projectFinish d '' {s : J → ℕ | IsPrecedenceFeasible G d s})
      (projectFinish d fun j => τ (.input j)) := by
  have hmono : Monotone (projectFinish d) := by
    intro s t hst
    exact Finset.sup_mono_fun fun j _ => Nat.add_le_add_right (hst j) (d j)
  exact hmono.map_isLeast (isLeast_input hτ hwalk)

end Cslib.Scheduling.ProjectNetwork
