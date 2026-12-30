/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.RealTime.PeriodicTasks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Prod.Lex.Basic

/-!
# The critical instant for a fixed-priority schedule

When higher-priority requests meet their deadlines, a synchronized request gives a time-demand
bound: by its last slot, all higher-priority requests released in the interval have finished.
Conversely, look back from an arbitrary release to the start of the uninterrupted run of
higher-priority slots. No higher-priority request carries work into this interval from before its
start, so the same bound guarantees completion. Induction on priority lets us apply the first
argument even when only the first synchronous requests are known to meet their deadlines.

## References

* [C. L. Liu and J. W. Layland, *Scheduling Algorithms for Multiprogramming in a Hard-Real-Time
  Environment* (§4, Theorem 1 and following remark)][liuLayland1973]
* [R. Bettati, *Priority Driven Scheduling* (p. 12)][bettati2016priority]
-/

namespace Cslib.Scheduling.RealTime

open Finset

variable {ι π : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder π]

private abbrev key (rule : PriorityRule ι π) (i : ι) := toLex (rule i 0, i)

private def higher (rule : PriorityRule ι π) (i : ι) := univ.filter fun j ↦ key rule j < key rule i

private theorem mem_higher {rule : PriorityRule ι π} {i j : ι} :
    j ∈ higher rule i ↔ key rule j < key rule i := by simp [higher]

private theorem runs_before {A : TaskSet ι} {rule : PriorityRule ι π}
    (fixed : IsFixedPriority ι π rule) {i : ι} {k t : ℕ}
    (live : IsLive A (produceSchedule A rule) i k t) :
    ∃ j, produceSchedule A rule t = some j ∧ key rule j ≤ key rule i := by
  obtain ⟨idle, run⟩ := produceSchedule_spec A rule t
  cases hs : produceSchedule A rule t with
  | none => exact (idle hs ⟨i, k, live⟩).elim
  | some j =>
    obtain ⟨l, _, _, h⟩ := run j hs
    have hle := h i k live
    rw [fixed j l 0, fixed i k 0] at hle
    exact ⟨j, rfl, Prod.Lex.toLex_le_toLex.mpr hle⟩

private def slots (σ : Schedule ι) (i : ι) (a b : ℕ) : Finset ℕ :=
  (Ico a b).filter fun t ↦ σ t = some i

omit [Fintype ι] in
private theorem mem_slots {σ : Schedule ι} {i : ι} {a b t : ℕ} :
    t ∈ slots σ i a b ↔ (a ≤ t ∧ t < b) ∧ σ t = some i := by simp [slots]

private abbrev workSlots (A : TaskSet ι) (σ : Schedule ι) (i : ι) (k t : ℕ) :=
  slots σ i (release A i k) (min t (deadline A i k))

omit [LinearOrder ι] in
private theorem deadline_eq (A : TaskSet ι) (i : ι) (k : ℕ) :
    deadline A i k = release A i k + (A i).T := by
  simp [deadline, release, Nat.succ_mul, Nat.add_assoc]

omit [LinearOrder ι] in
private theorem release_add (A : TaskSet ι) (i : ι) (k n : ℕ) :
    release A i (k + n) = release A i k + n * (A i).T := by
  simp [release, Nat.add_mul, Nat.add_assoc]

private theorem work_succ (A : TaskSet ι) (σ : Schedule ι) (i : ι) (k t : ℕ) :
    receivedWork A σ i k (t + 1) = receivedWork A σ i k t +
      if release A i k ≤ t ∧ t < deadline A i k ∧ σ t = some i then 1 else 0 := by
  unfold receivedWork
  by_cases ha : release A i k ≤ t
  · by_cases hd : t < deadline A i k
    · rw [min_eq_left (by omega), min_eq_left hd.le, Nat.Ico_succ_right_eq_insert_Ico ha,
        filter_insert]
      by_cases hs : σ t = some i <;> simp [ha, hd, hs, Nat.add_comm]
    · simp [hd, min_eq_right (by omega : deadline A i k ≤ t + 1), min_eq_right (le_of_not_gt hd)]
  · have h₁ : min (t + 1) (deadline A i k) ≤ release A i k := by omega
    have h₂ : min t (deadline A i k) ≤ release A i k := by omega
    simp [ha, Ico_eq_empty_of_le h₁, Ico_eq_empty_of_le h₂]

-- A scheduled task cannot receive an extra slot after its request has finished.
private theorem work_le_cost (A : TaskSet ι) (rule : PriorityRule ι π) (i : ι) (k t : ℕ) :
    receivedWork A (produceSchedule A rule) i k t ≤ (A i).C := by
  induction t with
  | zero => simp [receivedWork]
  | succ t ih =>
    rw [work_succ]
    split
    · rename_i h
      obtain ⟨l, live, _, _⟩ := (produceSchedule_spec A rule t).2 i h.2.2
      obtain rfl := request_window_unique A i t l k ⟨live.1, live.2.1⟩ ⟨h.1, h.2.1⟩
      exact live.2.2
    · simpa using ih

-- Find the last execution slot, not just a time by which the work is complete.
private theorem last_slot {A : TaskSet ι} {σ : Schedule ι} {i : ι} {k : ℕ}
    (ok : ¬ RequestOverflow A σ i k) :
    ∃ t, release A i k ≤ t ∧ t < deadline A i k ∧ σ t = some i ∧
      (A i).C ≤ receivedWork A σ i k (t + 1) ∧
      responseTime A σ i k = some (t + 1 - release A i k) := by
  classical
  have ex : ∃ u, (A i).C ≤ receivedWork A σ i k u := ⟨_, Nat.le_of_not_lt ok⟩
  have done := Nat.find_spec ex
  have early : ∀ {u}, u < Nat.find ex → ¬ (A i).C ≤ receivedWork A σ i k u := Nat.find_min ex
  cases h : Nat.find ex with
  | zero =>
    have pos := (A i).hC
    rw [h] at done
    simp [receivedWork] at done
    omega
  | succ t =>
    rw [h] at done early
    have lt := Nat.lt_of_not_ge (early (Nat.lt_succ_self t))
    have step := work_succ A σ i k t
    split at step
    · rename_i w
      exact ⟨t, w.1, w.2.1, w.2.2, done,
        responseTime_of_fulfilled A σ i k _ (fun _ hu ↦ Nat.lt_of_not_ge (early hu)) done⟩
    · omega

-- Look back to the first slot after the most recent slot not used by a higher task.
private theorem busy_start (A : TaskSet ι) {rule : PriorityRule ι π}
    (fixed : IsFixedPriority ι π rule) (i : ι) (a : ℕ) :
    ∃ b ≤ a, (∀ t, b ≤ t → t < a → ∃ j ∈ higher rule i, produceSchedule A rule t = some j) ∧
      ∀ j ∈ higher rule i, ∀ l t, b ≤ t → IsLive A (produceSchedule A rule) j l t →
        b ≤ release A j l := by
  induction a with
  | zero => exact ⟨0, le_rfl, by simp, by simp⟩
  | succ a ih =>
    by_cases busy : ∃ j ∈ higher rule i, produceSchedule A rule a = some j
    · obtain ⟨b, hba, before, clean⟩ := ih
      refine ⟨b, by omega, ?_, clean⟩
      intro t hbt ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact before t hbt ht
      · exact busy
    · refine ⟨a + 1, le_rfl, by omega, ?_⟩
      intro j hj l t ht live
      by_contra! old
      have earlier : IsLive A (produceSchedule A rule) j l a :=
        ⟨by omega, lt_of_le_of_lt (by omega) live.2.1,
          (receivedWork_mono A _ j l a t (by omega)).trans_lt live.2.2⟩
      obtain ⟨v, hv, hvj⟩ := runs_before fixed earlier
      exact busy ⟨v, mem_higher.mpr (hvj.trans_lt (mem_higher.mp hj)), hv⟩

-- Offsets of releases in a synchronous interval of length r, in units of one period.
private def arrivals (T r : ℕ) := (range r).filter fun n ↦ n * T < r

private def interference (A : TaskSet ι) (rule : PriorityRule ι π) (i : ι) (r : ℕ) :=
  ∑ j ∈ higher rule i, (arrivals (A j).T r).card * (A j).C

-- Without carry-in, each slot belongs to one of at most as many requests as in synchrony.
private theorem slots_upper (A : TaskSet ι) (rule : PriorityRule ι π) (j : ι) (b r : ℕ)
    (fresh : ∀ l t, b ≤ t → IsLive A (produceSchedule A rule) j l t → b ≤ release A j l) :
    (slots (produceSchedule A rule) j b (b + r)).card ≤ (arrivals (A j).T r).card * (A j).C := by
  have pos := (A j).hT
  have ex : ∃ q, b ≤ release A j q := by
    refine ⟨b, ?_⟩
    exact (Nat.le_mul_of_pos_right b pos).trans (Nat.le_add_left _ _)
  let q := Nat.find ex
  let W := fun n ↦ workSlots A (produceSchedule A rule) j (q + n) (b + r)
  have cover : slots (produceSchedule A rule) j b (b + r) ⊆ (arrivals (A j).T r).biUnion W := by
    intro t ht
    obtain ⟨⟨hb, he⟩, run⟩ := mem_slots.mp ht
    obtain ⟨l, live, _, _⟩ := (produceSchedule_spec A rule t).2 j run
    have hql : q ≤ l := Nat.find_min' ex (fresh l t hb live)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hql
    have start : b ≤ release A j q := Nat.find_spec ex
    have rel := live.1
    rw [release_add] at rel
    have hn : n * (A j).T < r := by omega
    have hnr := (Nat.le_mul_of_pos_right n pos).trans_lt hn
    exact mem_biUnion.mpr ⟨n, by simp [arrivals, hn, hnr],
      mem_slots.mpr ⟨⟨live.1, lt_min he live.2.1⟩, run⟩⟩
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ n ∈ arrivals (A j).T r, (W n).card := card_biUnion_le
    _ ≤ ∑ _n ∈ arrivals (A j).T r, (A j).C :=
      sum_le_sum fun n _ ↦ work_le_cost A rule j (q + n) (b + r)
    _ = _ := by simp

-- While the target is unfinished, each slot in the busy interval belongs either to a
-- higher task or to this very request (not an earlier request of the same task).
private theorem busy_cover (A : TaskSet ι) {rule : PriorityRule ι π}
    (fixed : IsFixedPriority ι π rule) (i : ι) (k b r : ℕ) (hb : b ≤ release A i k)
    (hr : r ≤ (A i).T) (late : receivedWork A (produceSchedule A rule) i k (release A i k + r) <
      (A i).C) (before : ∀ t, b ≤ t → t < release A i k →
        ∃ j ∈ higher rule i, produceSchedule A rule t = some j) :
    Ico b (b + r) ⊆ ((higher rule i).biUnion fun j ↦ slots (produceSchedule A rule) j b (b + r)) ∪
      workSlots A (produceSchedule A rule) i k (release A i k + r) := by
  intro t ht
  obtain ⟨lo, hi⟩ := mem_Ico.mp ht
  have high (h : ∃ j ∈ higher rule i, produceSchedule A rule t = some j) :=
    h.elim fun j ⟨hj, run⟩ ↦ mem_biUnion.mpr ⟨j, hj, mem_slots.mpr ⟨⟨lo, hi⟩, run⟩⟩
  apply mem_union.mpr
  by_cases start : t < release A i k
  · exact Or.inl (high (before t lo start))
  have hd : t < deadline A i k := by rw [deadline_eq]; omega
  have live : IsLive A (produceSchedule A rule) i k t :=
    ⟨by omega, hd, (receivedWork_mono A _ i k t _ (by omega)).trans_lt late⟩
  obtain ⟨j, run, hj⟩ := runs_before fixed live
  rcases hj.lt_or_eq with hlt | heq
  · exact Or.inl (high ⟨j, mem_higher.mpr hlt, run⟩)
  · obtain rfl : j = i := congrArg (fun x ↦ (ofLex x).2) heq
    exact Or.inr (mem_slots.mpr ⟨⟨live.1, lt_min (by omega) hd⟩, run⟩)

private theorem complete_of_budget (A : TaskSet ι) {rule : PriorityRule ι π}
    (fixed : IsFixedPriority ι π rule) (i : ι) (k r : ℕ) (hr : r ≤ (A i).T)
    (budget : interference A rule i r + (A i).C ≤ r) :
    (A i).C ≤ receivedWork A (produceSchedule A rule) i k (release A i k + r) := by
  by_contra! late
  obtain ⟨b, hb, before, fresh⟩ := busy_start A fixed i (release A i k)
  have cover := busy_cover A fixed i k b r hb hr late before
  have count := (card_le_card cover).trans (card_union_le _ _)
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at count
  have bound : ((higher rule i).biUnion fun j ↦ slots (produceSchedule A rule) j b (b + r)).card ≤
      interference A rule i r :=
    card_biUnion_le.trans (sum_le_sum fun j hj ↦ slots_upper A rule j b r (fresh j hj))
  change r ≤ _ + receivedWork A (produceSchedule A rule) i k (release A i k + r) at count
  omega

-- When a lower task runs, a higher request already released has either completed or expired.
-- Feasibility of that higher task rules out losing work in the latter case.
private theorem higher_done (A : TaskSet ι) {rule : PriorityRule ι π}
    (fixed : IsFixedPriority ι π rule) {i j : ι} {l t : ℕ} (hj : j ∈ higher rule i)
    (run : produceSchedule A rule t = some i) (released : release A j l ≤ t)
    (ok : ¬ RequestOverflow A (produceSchedule A rule) j l) :
    (A j).C ≤ receivedWork A (produceSchedule A rule) j l t := by
  by_cases hd : deadline A j l ≤ t
  · rw [receivedWork_stable_after_deadline A _ j l t hd]
    exact Nat.le_of_not_lt ok
  · by_contra! late
    have live : IsLive A (produceSchedule A rule) j l t := ⟨released, by omega, late⟩
    obtain ⟨v, hv, hle⟩ := runs_before fixed live
    obtain rfl := Option.some.inj (hv.symm.trans run)
    exact (mem_higher.mp hj).not_ge hle

-- Synchronous higher requests occupy disjoint windows, all starting inside the interval.
private theorem slots_lower (A : TaskSet ι) {rule : PriorityRule ι π}
    (fixed : IsFixedPriority ι π rule) {i j : ι} {a t l : ℕ} (hj : j ∈ higher rule i)
    (run : produceSchedule A rule t = some i) (sync : release A j l = a)
    (ok : ∀ n, ¬ RequestOverflow A (produceSchedule A rule) j n) :
    (arrivals (A j).T (t + 1 - a)).card * (A j).C ≤
      (slots (produceSchedule A rule) j a (t + 1)).card := by
  let J := arrivals (A j).T (t + 1 - a)
  let W := fun n ↦ workSlots A (produceSchedule A rule) j (l + n) t
  have sep : (J : Set ℕ).PairwiseDisjoint W := by
    intro n _ m _ ne
    apply Finset.disjoint_left.mpr
    intro s hs hs'
    obtain ⟨⟨lo, hi⟩, _⟩ := mem_slots.mp hs
    obtain ⟨⟨lo', hi'⟩, _⟩ := mem_slots.mp hs'
    exact ne (Nat.add_left_cancel (request_window_unique A j s (l + n) (l + m)
      ⟨lo, lt_of_lt_of_le hi (min_le_right ..)⟩ ⟨lo', lt_of_lt_of_le hi' (min_le_right ..)⟩))
  have sub : J.biUnion W ⊆ slots (produceSchedule A rule) j a (t + 1) := by
    intro s hs
    obtain ⟨n, _, hs⟩ := mem_biUnion.mp hs
    obtain ⟨⟨lo, hi⟩, hrun⟩ := mem_slots.mp hs
    rw [release_add, sync] at lo
    exact mem_slots.mpr ⟨⟨by omega, by omega⟩, hrun⟩
  calc
    _ = ∑ _n ∈ J, (A j).C := by simp [J]
    _ ≤ ∑ n ∈ J, (W n).card := by
      apply sum_le_sum
      intro n hn
      have off := (mem_filter.mp hn).2
      apply higher_done A fixed hj run _ (ok (l + n))
      rw [release_add, sync]
      change n * (A j).T < t + 1 - a at off
      omega
    _ = _ := (card_biUnion sep).symm
    _ ≤ _ := card_le_card sub

omit [Fintype ι] in
private theorem slot_capacity (σ : Schedule ι) (H : Finset ι) (a b : ℕ) :
    ∑ j ∈ H, (slots σ j a b).card ≤ b - a := by
  have sep : (H : Set ι).PairwiseDisjoint (fun j ↦ slots σ j a b) := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro t hi hj
    exact ne (Option.some.inj ((mem_slots.mp hi).2.symm.trans (mem_slots.mp hj).2))
  rw [← card_biUnion sep, ← Nat.card_Ico]
  apply card_le_card
  intro t ht
  obtain ⟨_, _, run⟩ := mem_biUnion.mp ht
  exact mem_Ico.mpr (mem_slots.mp run).1

-- The response at the critical instant is itself a feasible time-demand bound.
private theorem synchronous_budget (A : TaskSet ι) {rule : PriorityRule ι π}
    (fixed : IsFixedPriority ι π rule) (i : ι) (k : ℕ)
    (ok : ¬ RequestOverflow A (produceSchedule A rule) i k)
    (higherOk : ∀ j ∈ higher rule i, ∀ n, ¬ RequestOverflow A (produceSchedule A rule) j n)
    (sync : ∀ j ∈ higher rule i, ∃ l, release A j l = release A i k) :
    ∃ r ≤ (A i).T, responseTime A (produceSchedule A rule) i k = some r ∧
      interference A rule i r + (A i).C ≤ r := by
  obtain ⟨t, lo, hi, run, done, response⟩ := last_slot ok
  let a := release A i k
  let S := fun j ↦ slots (produceSchedule A rule) j a (t + 1)
  have bound : interference A rule i (t + 1 - a) ≤ ∑ j ∈ higher rule i, (S j).card := by
    apply sum_le_sum
    intro j hj
    obtain ⟨l, hl⟩ := sync j hj
    exact slots_lower A fixed hj run hl (higherOk j hj)
  have own : (A i).C ≤ (S i).card := by
    simpa only [receivedWork, min_eq_left (Nat.succ_le_of_lt hi), S, slots, a] using done
  have cap := slot_capacity (produceSchedule A rule) (insert i (higher rule i)) a (t + 1)
  rw [sum_insert (by simp [mem_higher])] at cap
  change (S i).card + ∑ j ∈ higher rule i, (S j).card ≤ t + 1 - a at cap
  rw [deadline_eq] at hi
  exact ⟨t + 1 - a, by dsimp [a]; omega, response, by omega⟩

private theorem response_le {A : TaskSet ι} {σ : Schedule ι} {i : ι} {k r r' : ℕ}
    (done : (A i).C ≤ receivedWork A σ i k (release A i k + r))
    (response : responseTime A σ i k = some r') : r' ≤ r := by
  classical
  have ex : ∃ t, (A i).C ≤ receivedWork A σ i k t := ⟨_, done⟩
  unfold responseTime at response
  rw [dite_eq_left ex, Option.some.injEq] at response
  have le := Nat.find_min' ex done
  omega

private theorem fewer_higher {rule : PriorityRule ι π} {i j : ι} (hj : j ∈ higher rule i) :
    (higher rule j).card < (higher rule i).card := by
  apply card_lt_card
  have sub : higher rule j ⊆ higher rule i :=
    fun _ h ↦ mem_higher.mpr ((mem_higher.mp h).trans (mem_higher.mp hj))
  exact (ssubset_iff_of_subset sub).mpr ⟨j, hj, by simp [mem_higher]⟩

/-- Fix the run-times and periods of a finite set of periodic tasks and a fixed priority rule.
Only periodic tasks run. Time is in slots, phases are arbitrary natural-number release offsets,
and the priority-driven schedule breaks equal priorities by the task index (smaller comes first).
Each request's deadline is its task's next release; an unfinished request is dropped then.

If the rule is feasible for every phase vector, then any request for task $i$ released together
with a request for every task preceding $i$ has a response time that is largest among all
requests for $i$ over all phase vectors. Precedence compares the fixed priorities first, then
indices. A missed deadline has no response time in this slot model.

Separately, if every first request in the all-zero phase vector is fulfilled by its deadline,
then the same rule is feasible for every phase vector. This implication does not assume
feasibility in advance.

Sources: C. L. Liu and J. W. Layland, *Scheduling algorithms for multiprogramming in a
hard-real-time environment*, J. ACM 20(1) (1973), 46–61, §4, Theorem 1 and the following remark;
R. Bettati, *Priority Driven Scheduling*, CPSC 663 lecture slides (2016), p. 12, for the
completion hypothesis in the response-time claim. The source does not prove this formulation
for a discrete scheduler that drops jobs at their deadlines. -/
public theorem critical_instant_theorem {ι π : Type*} [Fintype ι] [LinearOrder ι]
    [LinearOrder π] (tasks : TaskSet ι) (rule : PriorityRule ι π)
    (hfixed : IsFixedPriority ι π rule) :
    let phased : (ι → ℕ) → TaskSet ι := fun φ i ↦ { tasks i with phase := φ i }
    let sched := fun φ ↦ produceSchedule (phased φ) rule
    let zeroPhases : ι → ℕ := fun _ ↦ 0
    ((∀ φ, Feasible (phased φ) (sched φ)) →
      ∀ φ i k,
        (∀ j, (rule j 0 < rule i 0 ∨ (rule j 0 = rule i 0 ∧ j < i)) →
          ∃ l, release (phased φ) j l = release (phased φ) i k) →
        ∃ r, responseTime (phased φ) (sched φ) i k = some r ∧
          ∀ ψ l r', responseTime (phased ψ) (sched ψ) i l = some r' → r' ≤ r) ∧
    ((∀ i, ¬ RequestOverflow (phased zeroPhases) (sched zeroPhases) i 0) →
      ∀ φ, Feasible (phased φ) (sched φ)) := by
  intro phased sched zeroPhases
  constructor
  · intro feasible φ i k sync
    obtain ⟨r, hr, response, budget⟩ := synchronous_budget (phased φ) hfixed i k
      (feasible φ i k) (fun j _ ↦ feasible φ j)
      (fun j hj ↦ sync j (Prod.Lex.toLex_lt_toLex.mp (mem_higher.mp hj)))
    refine ⟨r, response, fun ψ l r' resp ↦ ?_⟩
    exact response_le (complete_of_budget (phased ψ) hfixed i l r hr budget) resp
  · intro first
    suffices all : ∀ i φ k, ¬ RequestOverflow (phased φ) (sched φ) i k from
      fun φ i k ↦ all i φ k
    intro i
    induction i using (measure fun j ↦ (higher rule j).card).wf.induction with
    | h i ih =>
      obtain ⟨r, hr, _, budget⟩ := synchronous_budget (phased zeroPhases) hfixed i 0
        (first i) (fun j hj ↦ ih j (fewer_higher hj) zeroPhases)
        (fun _ _ ↦ ⟨0, by simp [release, phased, zeroPhases]⟩)
      intro φ k
      have done := complete_of_budget (phased φ) hfixed i k r hr budget
      apply Nat.not_lt_of_ge (done.trans (receivedWork_mono _ _ _ _ _ _ ?_))
      rw [deadline_eq]
      exact Nat.add_le_add_left hr _

/-- **Optimality of rate-monotonic priorities.** Consider a finite, linearly ordered set of
independent periodic tasks on one processor, with no non-periodic routines. Each task has a
positive integer run-time and period. Its phase is an arbitrary nonnegative integer giving its
first release. Each request must receive its run-time in slots by the next release of that task.
In each slot the processor runs the pending request with the smallest priority value, breaking
ties by the least task index, and idles if none is pending. Unfinished requests expire at their
deadlines.

Suppose there is one assignment of priorities in a linear order, constant across each task's
requests, that meets every deadline for every choice of phases. Then assigning each task its
period as priority (shorter periods first) also meets every deadline for every choice of phases.

Source: [C. L. Liu and J. W. Layland, *Scheduling Algorithms for Multiprogramming in a
Hard-Real-Time Environment* (§4, Theorem 2)][liuLayland1973] (not read; unverified). -/
public theorem rate_monotonic_optimality {ι π : Type*} [Fintype ι] [LinearOrder ι]
    [LinearOrder π] (tasks : TaskSet ι) :
    let phased : (ι → ℕ) → TaskSet ι := fun φ i ↦ { tasks i with phase := φ i }
    (∃ rule : PriorityRule ι π, IsFixedPriority ι π rule ∧
      ∀ φ, Feasible (phased φ) (produceSchedule (phased φ) rule)) →
    ∀ φ, Feasible (phased φ) (produceSchedule (phased φ) (fun i _ ↦ (tasks i).T)) := by
  intro phased
  rintro ⟨rule, fixed, feasible⟩ φ i k
  let rm : PriorityRule ι ℕ := fun a _ ↦ (tasks a).T
  -- Take the last task in the original order among those up to and including i in period order.
  obtain ⟨j, hj, last⟩ := exists_max_image (insert i (higher rm i)) (key rule)
    (insert_nonempty i _)
  have sub : insert i (higher rm i) ⊆ insert j (higher rule j) := by
    intro a ha
    rcases (last a ha).lt_or_eq with lt | eq
    · exact mem_insert_of_mem (mem_higher.mpr lt)
    · exact mem_insert.mpr (.inl (congrArg (fun x ↦ (ofLex x).2) eq))
  have periods : (tasks j).T ≤ (tasks i).T := by
    rcases mem_insert.mp hj with rfl | h
    · exact le_rfl
    · exact (Prod.Lex.toLex_lt_toLex.mp (mem_higher.mp h)).elim
        (fun lt ↦ lt.le) (fun eq ↦ eq.1.le)
  let zero : ι → ℕ := fun _ ↦ 0
  obtain ⟨r, hr, _, budget⟩ := synchronous_budget (phased zero) fixed j 0
    (feasible zero j 0) (fun a _ ↦ feasible zero a)
    (fun _ _ ↦ ⟨0, by simp [release, phased, zero]⟩)
  have hri : r ≤ (tasks i).T := hr.trans periods
  -- The synchronous interval for j contains exactly one release each of j and i.
  have pos : 0 < r := (tasks j).hC.trans ((Nat.le_add_left _ _).trans budget)
  let demand := fun a ↦ (arrivals (tasks a).T r).card * (tasks a).C
  have cost (a : ι) (ha : r ≤ (tasks a).T) : demand a = (tasks a).C := by
    have single : arrivals (tasks a).T r = {0} := by
      ext n
      rw [arrivals, mem_filter, mem_range, mem_singleton]
      constructor
      · intro hn
        by_contra ne
        exact (ha.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ne))).not_gt hn.2
      · rintro rfl
        simp [pos]
    simp [demand, single]
  have le := sum_le_sum_of_subset (f := demand) sub
  rw [sum_insert (by simp [mem_higher]), sum_insert (by simp [mem_higher]), cost i hri,
    cost j hr, add_comm (tasks i).C, add_comm (tasks j).C] at le
  have done := complete_of_budget (phased φ) (rule := rm) (fun _ _ _ ↦ rfl) i k r hri
    (le.trans budget)
  apply Nat.not_lt_of_ge (done.trans (receivedWork_mono _ _ _ _ _ _ ?_))
  rw [deadline_eq]
  exact Nat.add_le_add_left hri _

end Cslib.Scheduling.RealTime
