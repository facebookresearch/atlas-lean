/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Parallel.PrecedenceScheduling
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max

/-!
# A precedence chain covering all idle times

At each event a fixed priority list pairs the ready tasks in order with the free processors
in index order. The resulting stopping condition extends to times between events, including
for real processing times. It suffices for the chain construction regardless of priority.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Parallel.PrecedenceSchedule

open Finset

variable {J : Type*} {m : ℕ}

/-- The stopping rule after assignments at time zero and at every positive completion time.
For precedence relation $R$, processing times $p$, start times $s$ and processor assignment
$π$, if a job has not started but all its predecessors have finished, every processor is
occupied. A job $u$ occupies $π(u)$ on $[s(u),s(u)+p(u))$, so simultaneous completions are
excluded and simultaneous starts of positive duration are included.

Source: R. L. Graham, “Bounds on Multiprocessing Timing Anomalies”, SIAM Journal on Applied
Mathematics 17(2), March 1969 journal version, pp. 416–429, §2, p. 416, and §3, proof of
Theorem 1, pp. 419–420, chain construction before inequality (2) (not read; unverified). -/
def EventFull (R : J → J → Prop) (p s : J → ℝ) (π : J → Fin m) : Prop :=
  ∀ t : ℝ, t = 0 ∨ (0 < t ∧ ∃ u, s u + p u = t) →
    ∀ v, t < s v → (∀ u, R u v → s u + p u ≤ t) →
      ∀ i, ∃ u, π u = i ∧ t ∈ Set.Ico (s u) (s u + p u)

variable {R : J → J → Prop} {p s : J → ℝ} {π : J → Fin m}

/-- The priority list contains every task exactly once. Starts occur only at zero or a
positive completion time. At each such event $t$, after all completions and before any
starts, take in list order the tasks that have not started earlier and whose predecessors
have finished. Take in index order the processors with no earlier task still running.
Pair the lists until one runs out. Exactly those pairs of task and processor start at $t$.

Source: R. L. Graham, “Bounds on Multiprocessing Timing Anomalies”, SIAM Journal on Applied
Mathematics 17(2), March 1969 journal version, pp. 416–429, §2, p. 416, and §3, proof of
Theorem 1, pp. 419–420, chain construction before inequality (2) (not read; unverified). -/
def FollowsPriorityList (order : List J) (R : J → J → Prop) (p s : J → ℝ) (π : J → Fin m) :
    Prop := by
  classical
  exact order.Nodup ∧ (∀ u, u ∈ order) ∧
    (∀ v, s v = 0 ∨ (0 < s v ∧ ∃ u, s u + p u = s v)) ∧
    ∀ t : ℝ, t = 0 ∨ (0 < t ∧ ∃ u, s u + p u = t) →
      let ready := order.filter fun v => decide (t ≤ s v ∧ ∀ u, R u v → s u + p u ≤ t)
      let free := (List.finRange m).filter fun i =>
        decide (¬ ∃ u, π u = i ∧ s u < t ∧ t < s u + p u)
      ∀ v i, (v, i) ∈ ready.zip free ↔ s v = t ∧ π v = i

/-- With positive durations, assigning by a fixed priority list leaves no ready task
waiting at an event unless every processor is occupied after the assignments. -/
theorem FollowsPriorityList.eventFull {order : List J}
    (h : FollowsPriorityList order R p s π) (hp : ∀ u, 0 < p u) : EventFull R p s π := by
  classical
  obtain ⟨_, hall, _, assign⟩ := h
  intro t ht v hv hr i
  have pairs := assign t ht
  dsimp only at pairs
  generalize hj : List.filter _ order = ready at pairs
  generalize hf : List.filter _ (List.finRange m) = free at pairs
  have hready : v ∈ ready := by
    rw [← hj, List.mem_filter, decide_eq_true_eq]
    exact ⟨hall v, hv.le, hr⟩
  rcases le_total ready.length free.length with hlen | hlen
  · rw [← List.map_fst_zip hlen] at hready
    obtain ⟨⟨u, j⟩, hu, rfl⟩ := List.mem_map.mp hready
    exact (hv.ne' ((pairs u j).mp hu).1).elim
  by_cases hbusy : ∃ u, π u = i ∧ s u < t ∧ t < s u + p u
  · obtain ⟨u, hu, hs, he⟩ := hbusy
    exact ⟨u, hu, hs.le, he⟩
  have hfree : i ∈ free := by
    rw [← hf, List.mem_filter, decide_eq_true_eq]
    exact ⟨List.mem_finRange i, hbusy⟩
  rw [← List.map_snd_zip hlen] at hfree
  obtain ⟨⟨u, j⟩, hu, rfl⟩ := List.mem_map.mp hfree
  obtain ⟨hs, hπ⟩ := (pairs u j).mp hu
  exact ⟨u, hπ, hs.le, hs.symm.trans_lt (lt_add_of_pos_right _ (hp u))⟩

-- Any job running at the last event at or before t is still running at t.
private theorem EventFull.busy [Finite J] (h : EventFull R p s π) (hpos : ∀ u, 0 < s u + p u)
    {t : ℝ} (ht : 0 ≤ t) {v : J} (hv : t < s v) (hr : ∀ u, R u v → s u + p u ≤ t)
    (i : Fin m) : ∃ u, π u = i ∧ t ∈ Set.Ico (s u) (s u + p u) := by
  classical
  let := Fintype.ofFinite J
  let events := insert 0 ((univ.image fun u => s u + p u).filter (· ≤ t))
  have hne : events.Nonempty := ⟨0, mem_insert_self ..⟩
  let r := events.max' hne
  have latest (u : J) (hu : s u + p u ≤ t) : s u + p u ≤ r :=
    le_max' events (s u + p u) (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_image_of_mem (fun j => s j + p j) (mem_univ u), hu⟩))
  have hr' : r ≤ t ∧ (r = 0 ∨ (0 < r ∧ ∃ u, s u + p u = r)) := by
    have hm : r ∈ events := max'_mem _ _
    rcases mem_insert.mp hm with h0 | he
    · exact ⟨h0.trans_le ht, Or.inl h0⟩
    obtain ⟨hi, hle⟩ := mem_filter.mp he
    obtain ⟨u, _, hu⟩ := mem_image.mp hi
    exact ⟨hle, Or.inr ⟨(hpos u).trans_eq hu, u, hu⟩⟩
  obtain ⟨u, hu, hs, hf⟩ := h r hr'.2 v (hr'.1.trans_lt hv) (fun j hj => latest j (hr j hj)) i
  exact ⟨u, hu, hs.trans hr'.1, lt_of_not_ge fun he => hf.not_ge (latest u he)⟩

variable [Fintype J]

/-- For a discrete precedence schedule, assign processors so that jobs running in the
same slot use distinct processors. Then the schedule is greedy exactly when the real-time
stopping rule holds for its start times and durations cast to the reals, with the graph
edges as prerequisites. -/
theorem greedy_iff_eventFull {G : Digraph J} {q : J → ℕ} (S : PrecedenceSchedule G q m)
    (π : J → Fin m) (hinj : ∀ t : ℕ, Set.InjOn π {j | S.start j ≤ t ∧ t < S.start j + q j}) :
    S.Greedy ↔ EventFull G.Adj (fun j => q j) (fun j => S.start j) π := by
  have full (t : ℕ) : slotLoad q S.start t = m ↔
      ∀ i, ∃ u, π u = i ∧ (t : ℝ) ∈ Set.Ico (S.start u : ℝ) (S.start u + (q u : ℝ)) := by
    let active := univ.filter fun j => S.start j ≤ t ∧ t < S.start j + q j
    have h : Set.InjOn π (active : Set J) := by simpa [active] using hinj t
    calc
      _ ↔ (active.image π).card = Fintype.card (Fin m) := by
        rw [card_image_of_injOn h, Fintype.card_fin]
        rfl
      _ ↔ _ := by
        rw [card_eq_iff_eq_univ, eq_univ_iff_forall]
        simp only [active, mem_image, mem_filter, mem_univ, true_and, Set.mem_Ico,
          ← Nat.cast_add, Nat.cast_le, Nat.cast_lt]
        exact forall_congr' fun _ => exists_congr fun _ => and_comm
  constructor
  · intro hg t he v hv hr
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = (k : ℝ) := by
      rcases he with rfl | ⟨_, u, rfl⟩
      · exact ⟨0, Nat.cast_zero.symm⟩
      · exact ⟨S.start u + q u, (Nat.cast_add ..).symm⟩
    apply (full k).mp
    dsimp only at hv hr
    exact hg k v (by exact_mod_cast hv) fun u hu => by exact_mod_cast hr u hu
  · intro h t v hv hr
    apply (full t).mpr
    have hpos (u : J) : (0 : ℝ) < S.start u + (q u : ℝ) := by
      exact_mod_cast Nat.add_pos_right (S.start u) (S.duration_pos u)
    exact h.busy hpos (Nat.cast_nonneg t) (v := v) (by exact_mod_cast hv)
      fun u hu => by exact_mod_cast hr u hu

/-- Let a finite nonempty set of tasks have strict precedence order $R$, positive real
durations $p$, nonnegative start times $s$ respecting precedence, and assignments $π$ to
$m \ge 1$ identical processors. The processor count is explicit although the assignment
of a nonempty set already implies positivity.

Assume the stopping rule after all assignments at zero and at each completion time.
This covers every fixed priority list with first ready task and lowest free processor.
Only the stopping rule is needed, independently of tie breaks and without a disjointness
assumption on tasks assigned to the same processor.

There is one nonempty chain of distinct tasks, of size at most the number of tasks, covering
all idle times. At every real time from zero up to but excluding the latest finish, if any
processor is idle, a chain task $u$ is executing on its interval $[s(u),s(u)+p(u))$.

Source: R. L. Graham, “Bounds on Multiprocessing Timing Anomalies”, SIAM Journal on Applied
Mathematics 17(2), March 1969 journal version, pp. 416–429, §2, p. 416, and §3, proof of
Theorem 1, pp. 419–420, chain construction before inequality (2) (not read; unverified). -/
theorem exists_idle_covering_chain [Nonempty J] [IsStrictOrder J R] (_hm : 0 < m)
    (hs : ∀ u, 0 ≤ s u) (hp : ∀ u, 0 < p u)
    (hprec : ∀ u v, R u v → s u + p u ≤ s v) (h : EventFull R p s π) :
    ∃ c : Finset J, c.Nonempty ∧ c.card ≤ Fintype.card J ∧ IsChain R (c : Set J) ∧
      ∀ t ∈ Set.Ico 0 (univ.sup' univ_nonempty fun u => s u + p u),
        ∀ i, (¬ ∃ u, π u = i ∧ t ∈ Set.Ico (s u) (s u + p u)) →
          ∃ u ∈ c, t ∈ Set.Ico (s u) (s u + p u) := by
  classical
  let f := fun u => s u + p u
  have hpos (u : J) : 0 < f u := add_pos_of_nonneg_of_pos (hs u) (hp u)
  have wf := Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) f)
  have build (v : J) : ∃ c : Finset J, v ∈ c ∧ IsChain R (c : Set J) ∧
      (∀ w ∈ c, w = v ∨ R w v) ∧
      ∀ t ∈ Set.Ico 0 (f v), ∀ i, (¬ ∃ u, π u = i ∧ t ∈ Set.Ico (s u) (f u)) →
        ∃ u ∈ c, t ∈ Set.Ico (s u) (f u) := by
    induction v using wf.induction with
    | h v ih =>
      have runs {t : ℝ} (ht : t ∈ Set.Ico 0 (f v)) (i : Fin m)
          (hi : ¬ ∃ u, π u = i ∧ t ∈ Set.Ico (s u) (f u)) (ready : ∀ u, R u v → f u ≤ t) :
          t ∈ Set.Ico (s v) (f v) :=
        ⟨le_of_not_gt fun hv => hi (h.busy hpos ht.1 hv ready i), ht.2⟩
      let pred := univ.filter fun u => R u v
      by_cases hne : pred.Nonempty
      · obtain ⟨u, hu, hmax⟩ := exists_max_image pred f hne
        have huv := (mem_filter.mp hu).2
        have hlt : f u < f v := (hprec u v huv).trans_lt (lt_add_of_pos_right _ (hp v))
        obtain ⟨c, _, hc, hbefore, cover⟩ := ih u hlt
        have earlier (w) (hw : w ∈ c) : R w v :=
          (hbefore w hw).elim (fun he => he.symm ▸ huv) (fun hwu => _root_.trans hwu huv)
        refine ⟨insert v c, mem_insert_self .., ?_, ?_, ?_⟩
        · rw [coe_insert]
          exact hc.insert fun w hw _ => Or.inr (earlier w hw)
        · intro w hw
          exact (mem_insert.mp hw).imp_right (earlier w)
        · intro t ht i hi
          by_cases htu : t < f u
          · obtain ⟨w, hw, ht'⟩ := cover t ⟨ht.1, htu⟩ i hi
            exact ⟨w, mem_insert_of_mem hw, ht'⟩
          exact ⟨v, mem_insert_self .., runs ht i hi fun w hw =>
            (hmax w (mem_filter.mpr ⟨mem_univ w, hw⟩)).trans (not_lt.mp htu)⟩
      · refine ⟨{v}, by simp, by simp, by simp, fun t ht i hi => ?_⟩
        exact ⟨v, mem_singleton_self _, runs ht i hi fun w hw =>
          (hne ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩⟩).elim⟩
  obtain ⟨v, _, hv⟩ := exists_mem_eq_sup' univ_nonempty f
  obtain ⟨c, hc, hchain, _, cover⟩ := build v
  refine ⟨c, ⟨v, hc⟩, card_le_univ _, hchain, ?_⟩
  rw [hv]
  exact cover

/-- For a nonempty finite task set with strict precedence order $R$, positive real
durations $p$ and $m \ge 1$ identical processors, take any fixed ordering of all tasks.
At zero and after all completions at each completion time, repeatedly assign the first
ready unstarted task to the lowest free processor until no assignment is possible.

There is a nonempty chain of distinct tasks of size at most the task count. At every real
time from zero up to but excluding the latest finish, if any processor is idle then some
chain task $u$ is running on $[s(u),s(u)+p(u))$.

Source: R. L. Graham, “Bounds on Multiprocessing Timing Anomalies”, SIAM Journal on Applied
Mathematics 17(2), March 1969 journal version, pp. 416–429, §2, p. 416, and §3, proof of
Theorem 1, pp. 419–420, chain construction before inequality (2) (not read; unverified). -/
theorem FollowsPriorityList.exists_idle_covering_chain [Nonempty J] [IsStrictOrder J R]
    {order : List J} (h : FollowsPriorityList order R p s π) (hm : 0 < m)
    (hp : ∀ u, 0 < p u) :
    ∃ c : Finset J, c.Nonempty ∧ c.card ≤ Fintype.card J ∧ IsChain R (c : Set J) ∧
      ∀ t ∈ Set.Ico 0 (univ.sup' univ_nonempty fun u => s u + p u),
        ∀ i, (¬ ∃ u, π u = i ∧ t ∈ Set.Ico (s u) (s u + p u)) →
          ∃ u ∈ c, t ∈ Set.Ico (s u) (s u + p u) := by
  have full := h.eventFull hp
  obtain ⟨_, _, event, assign⟩ := h
  have hs (v) : 0 ≤ s v := (event v).elim (fun he => he.ge) fun he => he.1.le
  have hprec (u v) (huv : R u v) : s u + p u ≤ s v := by
    have pair := (assign (s v) (event v) v (π v)).mpr ⟨rfl, rfl⟩
    have ready := (List.of_mem_zip pair).1
    simp only [List.mem_filter, decide_eq_true_eq] at ready
    exact ready.2.2 u huv
  exact PrecedenceSchedule.exists_idle_covering_chain hm hs hp hprec full

end Cslib.Algorithms.Lean.Parallel.PrecedenceSchedule
