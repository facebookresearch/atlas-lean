/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.RealTime.PeriodicTasks
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Order.Bounds.Defs
import CSLibExt.Scheduling.RealTime.CriticalInstant
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Response-time analysis for fixed-priority periodic tasks

Consider periodic tasks on one preemptive processor with a finite, linearly ordered index set
and positive integral run-times and periods. Priorities are fixed, distinct and linearly ordered.
Phases are arbitrary natural numbers. At the next release the previous request expires.

We use the phase convention and both conclusions of `critical_instant_theorem` in
`CSLibExt.Scheduling.RealTime.CriticalInstant`. This reduces feasibility for all phases to
the first requests at zero phases. While a first request is pending, we count the slots by task
and then by request. A fixed point by the deadline leaves enough slots for the request. Conversely,
under feasibility, all higher-priority requests released by its last slot have finished.
-/

namespace Cslib.Scheduling.RealTime

open Finset

variable {ι π : Type*} [tasksFinite : Fintype ι] [priorityOrder : LinearOrder π]

/-- **Response-time demand.** For a finite family of periodic tasks with positive integral
periods $T_j$ and run-times and a rule with linearly ordered priorities, count one run-time of
$i$ and $\lceil r/T_j\rceil$ run-times of each task $j$ whose first request has strictly
smaller priority value than that of $i$. Here $r$ is a natural number of slots; at $r=0$
only the run-time of $i$ counts. The phases do not enter this sum.

Source: [R. Bettati, *Priority Driven Scheduling*
(p. 13)][bettati2016priority] (not read; unverified). -/
@[expose] public def responseTimeDemand (A : TaskSet ι) (rule : PriorityRule ι π)
    (i : ι) (r : ℕ) : ℕ :=
  (A i).C + ∑ j ∈ univ.filter (fun j ↦ rule j 0 < rule i 0), (r ⌈/⌉ (A j).T) * (A j).C

-- With zero phase, division by the period assigns each slot of j to its request.
private theorem partition_by_request [dec : DecidableEq ι] (A : TaskSet ι) (σ : Schedule ι)
    (j : ι) (zero : (A j).phase = 0) (r : ℕ) :
    #{t ∈ range r | σ t = some j} =
      ∑ k ∈ range (r ⌈/⌉ (A j).T), receivedWork A σ j k r := by
  have pos : 0 < (A j).T := (A j).hT
  have cover : Set.MapsTo (fun t ↦ t / (A j).T)
      (↑((range r).filter fun t ↦ σ t = some j) : Set ℕ) ↑(range (r ⌈/⌉ (A j).T)) := by
    intro t ht
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.mul_comm]
    exact (mem_range.mp (mem_filter.mp ht).1).trans_le ((ceilDiv_le_iff_le_mul pos).mp le_rfl)
  rw [card_eq_sum_card_fiberwise cover]
  refine sum_congr rfl fun k _ ↦ congrArg card ?_
  ext t
  have window : t / (A j).T = k ↔ release A j k ≤ t ∧ t < deadline A j k := by
    simpa [currentRequest, zero] using currentRequest_spec A j t k (by simp [zero])
  simp only [mem_filter, mem_range, mem_Ico, window, lt_min_iff, and_assoc, and_left_comm, and_comm]

variable [indexOrder : LinearOrder ι]

-- Read the final execution slot from the set counted by `receivedWork`. Liveness there
-- prevents overservice and identifies the completion slot of a fulfilled request.
private theorem request_service (A : TaskSet ι) (rule : PriorityRule ι π) (i : ι) (k r : ℕ) :
    let σ := produceSchedule A rule
    receivedWork A σ i k r ≤ (A i).C ∧
      ((A i).C ≤ receivedWork A σ i k r →
        ∃ t < r, σ t = some i ∧ IsLive A σ i k t ∧ (A i).C ≤ receivedWork A σ i k (t + 1)) := by
  intro σ
  by_cases short : receivedWork A σ i k r < (A i).C
  · exact ⟨short.le, fun h ↦ (short.not_ge h).elim⟩
  let S := (Ico (release A i k) (min r (deadline A i k))).filter fun t ↦ σ t = some i
  have nonempty : S.Nonempty := card_pos.mp ((A i).hC.trans (le_of_not_gt short))
  let t := S.max' nonempty
  obtain ⟨win, run⟩ := mem_filter.mp (S.max'_mem nonempty)
  obtain ⟨lo, hi⟩ := mem_Ico.mp win
  obtain ⟨hr, hd⟩ := lt_min_iff.mp hi
  obtain ⟨l, live, _, _⟩ := (produceSchedule_spec A rule t).2 i run
  obtain rfl := request_window_unique A i t l k ⟨live.1, live.2.1⟩ ⟨lo, hd⟩
  have last : receivedWork A σ i l r ≤ receivedWork A σ i l (t + 1) := by
    refine card_le_card fun s hs ↦ ?_
    have hst : s ≤ t := S.le_max' s hs
    obtain ⟨hw, he⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hw).1, lt_min (Nat.lt_succ_of_le hst)
      ((mem_Ico.mp hw).2.trans_le (min_le_right ..))⟩, he⟩
  have step : receivedWork A σ i l (t + 1) = receivedWork A σ i l t + 1 := by
    rw [receivedWork, receivedWork, min_eq_left (Nat.succ_le_of_lt hd), min_eq_left hd.le,
      Nat.Ico_succ_right_eq_insert_Ico lo, filter_insert, ite_eq_left run, card_insert_of_notMem]
    simp
  exact ⟨last.trans (step.trans_le live.2.2), fun h ↦ ⟨t, hr, run, live, h.trans last⟩⟩

private theorem running_priority {A : TaskSet ι} {rule : PriorityRule ι π}
    (fixed : IsFixedPriority ι π rule) {i j : ι} {k t : ℕ}
    (run : produceSchedule A rule t = some j) (live : IsLive A (produceSchedule A rule) i k t) :
    rule j 0 ≤ rule i 0 := by
  obtain ⟨l, _, _, best⟩ := (produceSchedule_spec A rule t).2 j run
  rw [fixed j 0 l, fixed i 0 k]
  exact (best i k live).elim le_of_lt fun h ↦ h.1.le

-- Every slot before the first completion goes either to i or to a higher-priority request.
private theorem prefix_accounting (A : TaskSet ι) (zero : ∀ j, (A j).phase = 0)
    {rule : PriorityRule ι π} (fixed : IsFixedPriority ι π rule)
    (distinct : Function.Injective fun j ↦ rule j 0) (i : ι) (r : ℕ) (hr : r ≤ (A i).T)
    (early : ∀ t < r, receivedWork A (produceSchedule A rule) i 0 t < (A i).C) :
    r = receivedWork A (produceSchedule A rule) i 0 r +
      ∑ j ∈ univ.filter (fun j ↦ rule j 0 < rule i 0),
        ∑ k ∈ range (r ⌈/⌉ (A j).T), receivedWork A (produceSchedule A rule) j k r := by
  let σ := produceSchedule A rule
  let hp := univ.filter fun j ↦ rule j 0 < rule i 0
  have busy : Set.MapsTo σ (↑(range r) : Set ℕ) ↑((insert i hp).image some) := by
    intro t ht
    have htr := mem_range.mp ht
    have live : IsLive A σ i 0 t :=
      ⟨by simp [release, zero], by simpa [deadline, zero] using htr.trans_le hr, early t htr⟩
    cases run : σ t with
    | none => exact ((produceSchedule_spec A rule t).1 run ⟨i, 0, live⟩).elim
    | some j =>
      apply mem_image_of_mem
      rcases (running_priority fixed run live).lt_or_eq with h | h
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact mem_insert.mpr (Or.inl (distinct h))
  have count := card_eq_sum_card_fiberwise busy
  rw [card_range, sum_image (fun _ _ _ _ ↦ Option.some.inj), sum_insert (by simp [hp])] at count
  refine count.trans (congrArg₂ (· + ·) ?_ ?_)
  · simp [receivedWork, release, deadline, zero, min_eq_left hr, Nat.Ico_zero_eq_range, σ]
  · exact sum_congr rfl fun j _ ↦ partition_by_request A σ j (zero j) r

-- This direction does not require the higher-priority requests to meet their deadlines.
private theorem lt_demand_of_unfinished (A : TaskSet ι) (zero : ∀ j, (A j).phase = 0)
    {rule : PriorityRule ι π} (fixed : IsFixedPriority ι π rule)
    (distinct : Function.Injective fun j ↦ rule j 0) (i : ι) (r : ℕ) (hr : r ≤ (A i).T)
    (short : receivedWork A (produceSchedule A rule) i 0 r < (A i).C) :
    r < responseTimeDemand A rule i r := by
  have early := fun t (ht : t < r) ↦ (receivedWork_mono A _ i 0 t r ht.le).trans_lt short
  refine (prefix_accounting A zero fixed distinct i r hr early).trans_lt
    (Nat.add_lt_add_of_lt_of_le short (sum_le_sum fun j _ ↦ ?_))
  simpa using sum_le_card_nsmul (range (r ⌈/⌉ (A j).T))
    (fun k ↦ receivedWork A (produceSchedule A rule) j k r) (A j).C
    (fun k _ ↦ (request_service A rule j k r).1)

-- At the last slot, every higher-priority request released so far has finished: none
-- could be live, and feasibility rules out a drop. Thus the count is exact.
private theorem synchronous_response (A : TaskSet ι) (zero : ∀ j, (A j).phase = 0)
    {rule : PriorityRule ι π} (fixed : IsFixedPriority ι π rule)
    (distinct : Function.Injective fun j ↦ rule j 0) (ok : Feasible A (produceSchedule A rule))
    (i : ι) :
    ∃ r ≤ (A i).T, IsLeast {s | 0 < s ∧ responseTimeDemand A rule i s = s} r ∧
      responseTime A (produceSchedule A rule) i 0 = some r := by
  let σ := produceSchedule A rule
  obtain ⟨t, ht, run, live, done⟩ :=
    (request_service A rule i 0 (deadline A i 0)).2 (Nat.le_of_not_lt (ok i 0))
  have hr : t + 1 ≤ (A i).T := by simpa [deadline, zero] using Nat.succ_le_of_lt ht
  have early (s : ℕ) (hs : s < t + 1) : receivedWork A σ i 0 s < (A i).C :=
    (receivedWork_mono A σ i 0 s t (Nat.le_of_lt_succ hs)).trans_lt live.2.2
  refine ⟨t + 1, hr, ⟨⟨Nat.succ_pos _, ?_⟩, ?_⟩, ?_⟩
  · refine Eq.trans ?_ (prefix_accounting A zero fixed distinct i (t + 1) hr early).symm
    refine congrArg₂ (· + ·) (le_antisymm done (request_service A rule i 0 _).1) ?_
    refine sum_congr rfl fun j hj ↦ Eq.symm ?_
    refine (sum_const_nat ?_).trans (by rw [card_range])
    intro k hk
    apply le_antisymm (request_service A rule j k _).1
    by_contra! missing
    have released : release A j k ≤ t := by
      have earlier := mem_range.mp hk
      rw [← not_le, ceilDiv_le_iff_le_mul (A j).hT, not_le, Nat.mul_comm] at earlier
      simpa [release, zero] using Nat.le_of_lt_succ earlier
    have pending : IsLive A σ j k t := by
      refine ⟨released, ?_, (receivedWork_mono A σ j k t _ (Nat.le_succ t)).trans_lt missing⟩
      by_contra! expired
      rw [receivedWork_stable_after_deadline A _ j k _ (expired.trans (Nat.le_succ t))] at missing
      exact ok j k missing
    exact (mem_filter.mp hj).2.not_ge (running_priority fixed run pending)
  · intro s hs
    by_contra! smaller
    exact (lt_demand_of_unfinished A zero fixed distinct i s (smaller.le.trans hr)
      (early s smaller)).ne hs.2.symm
  · simpa [release, zero] using responseTime_of_fulfilled A σ i 0 (t + 1) early done

/-- **Response-time analysis for fixed-priority periodic tasks.** Take a finite, linearly
ordered set of tasks with positive integer run-times $C_i$ and periods $T_i$. Use a fixed rule
with distinct priorities in a linear order. In each slot the one processor runs the pending
task of smallest priority value, preempting as needed. Each task first releases at its chosen
natural-number phase, then every period. An unfinished request is dropped at the next release
and has no response time.

The schedule meets every deadline for every choice of phases if and only if each task $i$ has
a positive integer $r \le T_i$ satisfying $W_i(r)=r$, where $W_i(r)$ is $C_i$ plus
$\lceil r/T_j\rceil C_j$ for each higher-priority task $j$. Under this feasibility condition,
the largest elapsed time from release to completion over all requests of $i$ and all phases
is the least positive fixed point of $W_i$. With no tasks both conclusions are vacuous.
The discrete result with deadline drops is derived here.

Source: [R. Bettati, *Priority Driven Scheduling*
(pp. 13 and 16)][bettati2016priority] (not read; unverified). -/
public theorem fixed_priority_response_time_analysis (tasks : TaskSet ι) (rule : PriorityRule ι π)
    (fixed : IsFixedPriority ι π rule) (distinct : Function.Injective fun j ↦ rule j 0) :
    let phased : (ι → ℕ) → TaskSet ι := fun φ i ↦ { tasks i with phase := φ i }
    let sched := fun φ ↦ produceSchedule (phased φ) rule
    let feasible := ∀ φ, Feasible (phased φ) (sched φ)
    let W := responseTimeDemand tasks rule
    (feasible ↔ ∀ i, ∃ r, 0 < r ∧ r ≤ (tasks i).T ∧ W i r = r) ∧
      (feasible → ∀ i, ∃ r, IsLeast {s | 0 < s ∧ W i s = s} r ∧
        IsGreatest {s | ∃ φ k, responseTime (phased φ) (sched φ) i k = some s} r) := by
  intro phased sched feasible W
  let φ₀ : ι → ℕ := fun _ ↦ 0
  have critical := critical_instant_theorem tasks rule fixed
  have first (ok : feasible) (i : ι) :=
    synchronous_response (phased φ₀) (fun _ ↦ rfl) fixed distinct (ok φ₀) i
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ok i
    obtain ⟨r, hr, least, _⟩ := first ok i
    exact ⟨r, least.1.1, hr, least.1.2⟩
  · intro test
    apply critical.2
    intro i overflow
    obtain ⟨r, _, hr, eq⟩ := test i
    have hd : r ≤ deadline (phased φ₀) i 0 := by simpa [deadline, phased, φ₀] using hr
    have short := (receivedWork_mono (phased φ₀) (sched φ₀) i 0 r _ hd).trans_lt overflow
    exact (lt_demand_of_unfinished (phased φ₀) (fun _ ↦ rfl) fixed distinct i r hr short).ne eq.symm
  · intro ok i
    obtain ⟨r, _, least, resp⟩ := first ok i
    obtain ⟨s, hs, bound⟩ := critical.1 ok φ₀ i 0 (fun _ _ ↦ ⟨0, by simp [release, φ₀]⟩)
    obtain rfl := Option.some.inj (hs.symm.trans resp)
    refine ⟨_, least, ⟨φ₀, 0, resp⟩, ?_⟩
    rintro u ⟨φ, k, hu⟩
    exact bound φ k u hu

end Cslib.Scheduling.RealTime
