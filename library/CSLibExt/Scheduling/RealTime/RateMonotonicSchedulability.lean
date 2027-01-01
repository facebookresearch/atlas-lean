/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.RealTime.PeriodicTasks
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Fin
import CSLibExt.Scheduling.RealTime.CriticalInstant
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Div

/-!
# The exact schedulability test for rate-monotonic scheduling

Periodic tasks `0, …, n - 1` are listed by nondecreasing period and scheduled on one processor by
the rate-monotonic rule: the priority of every request is its task's period, a shorter period being
more urgent, and equal periods are ordered by index. The test looks, for each task `i`, only at the
scheduling points of `i`, the multiples `l * T k` with `k ≤ i`, `1 ≤ l` and `l * T k ≤ T i`.

## Main results

* `schedulingPoints`: the scheduling points of a task, as pairs `(k, l)`.
* `sum_ceil_eq_demand_div`: the sum in the test is a processor demand divided by the window length.
* `exact_rate_monotonic_schedulability_test`: every request meets its deadline for all phases
  exactly when, for each task, the least value of that sum over its scheduling points is at most
  `1`.

## Proof

By `critical_instant_theorem`, only the first requests at the zero phases matter. Group the slots
before `w` in which a task `j` runs by the request they serve: there are `⌈w / T j⌉` requests, each
served in at most `C j` slots. If the first request of `i` were unfinished at a point `w` whose
demand is at most `w`, tasks of index at most `i` would fill all slots before `w` without using up
the demand. Conversely, when the first request of `i` finishes, at time `r`, every earlier request
of a task of smaller index has been served in full, so the demand before `r` is at most `r`. The
demand does not change from `r` to the next multiple of a period `T k` with `k ≤ i`, which is a
scheduling point of `i`.

## Implementation notes

`schedulingPoints_nonempty`, which the statement of the test needs, carries a plain comment rather
than a docstring, so that it gets no wiki page of its own.

## References

* [C. L. Liu and J. W. Layland, *Scheduling Algorithms for Multiprogramming in a Hard-Real-Time
  Environment* (§§3–4) (not read; unverified)][liuLayland1973]
* L. Sha, R. Rajkumar and J. P. Lehoczky, *Priority inheritance protocols: an approach to real-time
  synchronization*, IEEE Transactions on Computers 39(9) (1990), 1175–1185, Section V, Theorem 15
  (not read; unverified)
-/

namespace Cslib.Scheduling.RealTime

open Finset

variable {n : ℕ}

/-- **Scheduling points of a task.** Let tasks $0, \dots, n-1$ have periods $T_0, \dots, T_{n-1}$,
all positive natural numbers. The scheduling points of task $i$ are the pairs $(k, l)$ of a task
$k \le i$ and a natural number $l$ with $1 \le l \le \lfloor T_i/T_k \rfloor$. The pair $(k, l)$
stands for the time $l T_k$.

Source: L. Sha, R. Rajkumar and J. P. Lehoczky, *Priority inheritance protocols: an approach to
real-time synchronization*, IEEE Transactions on Computers 39(9) (1990), 1175–1185, Section V,
Theorem 15 (not read; unverified). -/
@[expose] public def schedulingPoints (tasks : TaskSet (Fin n)) (i : Fin n) :
    Finset ((_ : Fin n) × ℕ) :=
  (Iic i).sigma fun k ↦ Icc 1 ((tasks i).T / (tasks k).T)

-- The pair `(i, 1)`, which stands for the end of the first period of `i`, is a scheduling point.
public theorem schedulingPoints_nonempty (tasks : TaskSet (Fin n)) (i : Fin n) :
    (schedulingPoints tasks i).Nonempty :=
  ⟨⟨i, 1⟩, by simp [schedulingPoints, Nat.div_self (tasks i).hT]⟩

private theorem lt_ceilDiv {a T w : ℕ} (hT : 0 < T) : a < w ⌈/⌉ T ↔ a * T < w := by
  rw [mul_comm]
  exact (gc_mul_ceilDiv hT).lt_iff_lt

private theorem ceil_div (w : ℕ) {T : ℕ} (hT : 0 < T) : ⌈(w : ℚ) / T⌉ = (w ⌈/⌉ T : ℕ) := by
  rw [← Int.natCast_ceil_eq_ceil (by positivity), Nat.cast_inj]
  refine eq_of_forall_ge_iff fun c ↦ ?_
  rw [Nat.ceil_le, div_le_iff₀ (by exact_mod_cast hT), ceilDiv_le_iff_le_mul hT, mul_comm T]
  exact_mod_cast Iff.rfl

-- The run-times of the `⌈w / T⌉` requests of each task `j ≤ i` before `w`, with zero phases.
private def demand (A : TaskSet (Fin n)) (i : Fin n) (w : ℕ) : ℕ :=
  ∑ j ∈ Iic i, (A j).C * (w ⌈/⌉ (A j).T)

private theorem sum_ceil_eq (A : TaskSet (Fin n)) (i : Fin n) (w : ℕ) :
    ∑ j ∈ Iic i, ((A j).C : ℚ) / w * ⌈(w : ℚ) / (A j).T⌉ = (demand A i w : ℕ) / w := by
  rw [demand, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [ceil_div w (A j).hT, Nat.cast_mul, Int.cast_natCast, div_mul_eq_mul_div]

/-- **The demand of a synchronous window.** Let tasks $0, \dots, n-1$ have run-times $C_j$ and
periods $T_j$, all positive natural numbers. For a task $i$ and a natural number $w$,
$$\sum_{j \le i} \frac{C_j}{w} \left\lceil \frac{w}{T_j} \right\rceil
  = \frac{1}{w} \sum_{j \le i} C_j N_j(w),$$
where $N_j(w)$ is the number of requests that task $j$ makes in the half-open window $[0, w)$ when
its first request is made at time $0$; a request at time $w$ does not count. So the left side is the
processor demand of these requests of the tasks $j \le i$ divided by the length of the window. For
$w = 0$ both sides are $0$, as division by zero gives zero. The identity is derived here. -/
public theorem sum_ceil_eq_demand_div (tasks : TaskSet (Fin n)) (i : Fin n) (w : ℕ) :
    ∑ j ∈ Iic i, ((tasks j).C : ℚ) / w * ⌈(w : ℚ) / (tasks j).T⌉ =
      (∑ j ∈ Iic i, (tasks j).C *
        {m | release (fun j ↦ { tasks j with phase := 0 }) j m < w}.ncard : ℕ) / w := by
  rw [sum_ceil_eq, demand]
  congr! 4 with j
  have count : {m | release (fun j ↦ { tasks j with phase := 0 }) j m < w} =
      (range (w ⌈/⌉ (tasks j).T) : Set ℕ) := by
    ext m
    simp [release, lt_ceilDiv (tasks j).hT]
  rw [count, Set.ncard_coe_finset, card_range]

private abbrev rate (A : TaskSet (Fin n)) : PriorityRule (Fin n) ℕ := fun i _ ↦ (A i).T

-- While a request of `i` is pending, some task of index at most `i` runs.
private theorem exists_run_le {A : TaskSet (Fin n)} (mono : Monotone fun i ↦ (A i).T)
    {i : Fin n} {k t : ℕ} (live : IsLive A (produceSchedule A (rate A)) i k t) :
    ∃ j ≤ i, produceSchedule A (rate A) t = some j := by
  obtain ⟨idle, run⟩ := produceSchedule_spec A (rate A) t
  cases h : produceSchedule A (rate A) t with
  | none => exact absurd ⟨i, k, live⟩ (idle h)
  | some j =>
    obtain ⟨_, -, -, best⟩ := run j h
    exact ⟨j, (best i k live).elim (fun lt ↦ (mono.reflect_lt lt).le) And.right, rfl⟩

-- With phase `0`, slot `t` lies in the window of request `t / T`.
private theorem window_iff {A : TaskSet (Fin n)} {j : Fin n} (zero : (A j).phase = 0) {k t : ℕ} :
    release A j k ≤ t ∧ t < deadline A j k ↔ t / (A j).T = k := by
  rw [← currentRequest_spec A j t k (by omega)]
  simp [currentRequest, zero]

-- The slots of `j` before `w` serve `⌈w / T⌉` requests, and each request at most `C` times, as the
-- last of its slots still finds it pending.
private theorem card_run_le {A : TaskSet (Fin n)} {j : Fin n} (rule : PriorityRule (Fin n) ℕ)
    (zero : (A j).phase = 0) (w : ℕ) :
    #{t ∈ range w | produceSchedule A rule t = some j} ≤ (A j).C * (w ⌈/⌉ (A j).T) := by
  rw [← card_range (w ⌈/⌉ (A j).T)]
  refine card_le_mul_card_image_of_maps_to (f := (· / (A j).T)) (fun t ht ↦ ?_) _ fun k _ ↦ ?_
  · rw [mem_range, lt_ceilDiv (A j).hT]
    exact (Nat.div_mul_le_self t _).trans_lt (mem_range.mp (mem_filter.mp ht).1)
  obtain empty | ne := ({t ∈ {t ∈ range w | produceSchedule A rule t = some j} |
    t / (A j).T = k}).eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨last, slot, latest⟩ := exists_max_image _ id ne
  simp only [mem_filter] at slot latest
  obtain ⟨l, live, -, -⟩ := (produceSchedule_spec A rule last).2 j slot.1.2
  obtain rfl : l = k := ((window_iff zero).mp ⟨live.1, live.2.1⟩).symm.trans slot.2
  refine (card_le_card fun t ht ↦ ?_).trans ((card_insert_le last _).trans live.2.2)
  rw [mem_filter, mem_filter] at ht
  obtain rfl | ne := eq_or_ne t last
  · exact mem_insert_self _ _
  obtain ⟨rel, dead⟩ := (window_iff zero).mpr ht.2
  exact mem_insert_of_mem (mem_filter.mpr
    ⟨mem_Ico.mpr ⟨rel, lt_min (lt_of_le_of_ne (latest t ht) ne) dead⟩, ht.1.2⟩)

-- If each request of `j` released before `w` is served in full by `w`, those services are disjoint.
private theorem le_card_run {A : TaskSet (Fin n)} {j : Fin n} (σ : Schedule (Fin n))
    (zero : (A j).phase = 0) (w : ℕ)
    (served : ∀ k, release A j k < w → (A j).C ≤ receivedWork A σ j k w) :
    (A j).C * (w ⌈/⌉ (A j).T) ≤ #{t ∈ range w | σ t = some j} := by
  rw [← card_range (w ⌈/⌉ (A j).T)]
  refine mul_card_image_le_card_of_maps_to (f := (· / (A j).T)) (fun t ht ↦ ?_) _ fun k hk ↦ ?_
  · rw [mem_range, lt_ceilDiv (A j).hT]
    exact (Nat.div_mul_le_self t _).trans_lt (mem_range.mp (mem_filter.mp ht).1)
  have early : release A j k < w := by
    rwa [release, zero, Nat.zero_add, ← lt_ceilDiv (A j).hT, ← mem_range]
  refine (served k early).trans (card_le_card fun t ht ↦ ?_)
  obtain ⟨slot, run⟩ := mem_filter.mp ht
  obtain ⟨rel, before⟩ := mem_Ico.mp slot
  obtain ⟨hw, dead⟩ := lt_min_iff.mp before
  exact mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr hw, run⟩, (window_iff zero).mp ⟨rel, dead⟩⟩

private theorem sum_card_run (σ : Schedule (Fin n)) (i : Fin n) (w : ℕ) :
    ∑ j ∈ Iic i, #{t ∈ range w | σ t = some j} = #{t ∈ range w | ∃ j ≤ i, σ t = some j} := by
  have map := sum_map (Iic i) Function.Embedding.some fun o ↦ #{t ∈ range w | σ t = o}
  rw [sum_card_fiberwise_eq_card_filter] at map
  simpa [eq_comm] using map.symm

-- A window no longer than the period whose demand fits into it completes the first request.
private theorem not_overflow_of_demand_le {A : TaskSet (Fin n)} (zero : ∀ j, (A j).phase = 0)
    (mono : Monotone fun i ↦ (A i).T) {i : Fin n} {w : ℕ} (hw : 0 < w) (short : w ≤ (A i).T)
    (fits : demand A i w ≤ w) : ¬ RequestOverflow A (produceSchedule A (rate A)) i 0 := by
  intro late
  have dead : deadline A i 0 = (A i).T := by simp [deadline, zero]
  -- The first request of `i` is pending throughout, so no slot before `w` is lost.
  have busy : #{t ∈ range w | ∃ j ≤ i, produceSchedule A (rate A) t = some j} = w := by
    rw [filter_true_of_mem, card_range]
    intro t ht
    have before : t < deadline A i 0 := dead ▸ (mem_range.mp ht).trans_le short
    exact exists_run_le mono ⟨by simp [release, zero], before,
      (receivedWork_mono A _ i 0 t _ before.le).trans_lt late⟩
  have own : #{t ∈ range w | produceSchedule A (rate A) t = some i} <
      (A i).C * (w ⌈/⌉ (A i).T) := by
    refine (card_le_card fun t ht ↦ ?_).trans_lt
      (late.trans_le (Nat.le_mul_of_pos_right _ ((lt_ceilDiv (A i).hT).mpr (by simpa using hw))))
    obtain ⟨ht, run⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by simp [release, zero], ?_⟩, run⟩
    rw [min_self, dead]
    exact (mem_range.mp ht).trans_le short
  have := sum_lt_sum (fun j _ ↦ card_run_le (rate A) (zero j) w) ⟨i, mem_Iic.mpr le_rfl, own⟩
  rw [sum_card_run, busy] at this
  exact this.not_ge fits

-- At the time the first request of `i` completes, the demand so far has been met.
private theorem exists_demand_le {A : TaskSet (Fin n)} (zero : ∀ j, (A j).phase = 0)
    (mono : Monotone fun i ↦ (A i).T) (feasible : Feasible A (produceSchedule A (rate A)))
    (i : Fin n) : ∃ r, 0 < r ∧ r ≤ (A i).T ∧ demand A i r ≤ r := by
  have dead : deadline A i 0 = (A i).T := by simp [deadline, zero]
  have fulfilled := not_lt.mp (feasible i 0)
  rw [receivedWork, min_self] at fulfilled
  obtain ⟨t, slot, latest⟩ := exists_max_image _ id (card_pos.mp ((A i).hC.trans fulfilled))
  obtain ⟨inside, run⟩ := mem_filter.mp slot
  obtain ⟨-, before⟩ := mem_Ico.mp inside
  refine ⟨t + 1, t.succ_pos, dead ▸ before, ?_⟩
  refine (sum_le_sum fun j hj ↦ le_card_run (produceSchedule A (rate A)) (zero j) (t + 1)
    fun k early ↦ ?_).trans ((sum_card_run _ i _).trans_le ((card_filter_le _ _).trans_eq
      (card_range _)))
  obtain rfl | ne := eq_or_ne j i
  · -- The request that completes is the first one, as `t` lies in its period.
    obtain rfl : k = 0 := by
      rw [release, zero, Nat.zero_add] at early
      by_contra pos
      have := Nat.le_mul_of_pos_left (A j).T (Nat.pos_of_ne_zero pos)
      omega
    refine fulfilled.trans (card_le_card fun s hs ↦ ?_)
    obtain ⟨hs', run'⟩ := mem_filter.mp hs
    obtain ⟨rel, lt⟩ := mem_Ico.mp hs'
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨rel, lt_min (Nat.lt_succ_of_le (latest s hs)) lt⟩, run'⟩
  · -- A request of a more urgent task cannot be pending in slot `t`, where `i` runs.
    refine le_trans ?_ (receivedWork_mono A _ j k t (t + 1) t.le_succ)
    by_contra! late
    obtain ⟨l, -, -, best⟩ := (produceSchedule_spec A (rate A) t).2 i run
    have lt : j < i := lt_of_le_of_ne (mem_Iic.mp hj) ne
    have pending : IsLive A (produceSchedule A (rate A)) j k t := by
      refine ⟨Nat.le_of_lt_succ early, not_le.mp fun expired ↦ ?_, late⟩
      rw [receivedWork_stable_after_deadline A _ j k t expired] at late
      exact feasible j k late
    obtain slower | ⟨-, le⟩ := best j k pending
    · exact slower.not_ge (mono lt.le)
    · exact lt.not_ge le

-- The demand is constant from `r` to the next multiple of a period of a task of index at most `i`.
private theorem exists_schedulingPoint (A : TaskSet (Fin n)) {i : Fin n} {r : ℕ} (pos : 0 < r)
    (short : r ≤ (A i).T) (fits : demand A i r ≤ r) :
    ∃ p ∈ schedulingPoints A i, demand A i (p.2 * (A p.1).T) ≤ p.2 * (A p.1).T := by
  obtain ⟨k, hk, least⟩ := exists_min_image (Iic i) (fun k ↦ (r ⌈/⌉ (A k).T) * (A k).T)
    ⟨i, mem_Iic.mpr le_rfl⟩
  have one : r ⌈/⌉ (A i).T ≤ 1 := by rwa [ceilDiv_le_iff_le_mul (A i).hT, mul_one]
  have bound : (r ⌈/⌉ (A k).T) * (A k).T ≤ (A i).T :=
    (least i (mem_Iic.mpr le_rfl)).trans ((Nat.mul_le_mul_right _ one).trans_eq (Nat.one_mul _))
  have next : r ≤ (r ⌈/⌉ (A k).T) * (A k).T := by
    rw [mul_comm]
    exact (ceilDiv_le_iff_le_mul (A k).hT).mp le_rfl
  refine ⟨⟨k, r ⌈/⌉ (A k).T⟩, mem_sigma.mpr ⟨hk, mem_Icc.mpr
    ⟨(lt_ceilDiv (A k).hT).mpr (by simpa using pos), (Nat.le_div_iff_mul_le (A k).hT).mpr bound⟩⟩,
    (sum_le_sum fun j hj ↦ Nat.mul_le_mul_left _ ?_).trans (fits.trans next)⟩
  rw [ceilDiv_le_iff_le_mul (A j).hT, mul_comm (A j).T]
  exact least j hj

/-- **The exact rate-monotonic schedulability test.** Let tasks $0, \dots, n-1$ of the Liu–Layland
periodic task model, in discrete time, have run-times $C_j \ge 1$ and periods $T_j \ge 1$, natural
numbers with $T_0 \le T_1 \le \dots \le T_{n-1}$. In each slot of the one processor, the
rate-monotonic algorithm runs the task of shortest period among those with a pending request, the
one of least index among equal periods, and idles if no request is pending. The deadline of a
request is the next release of its task, and a request unfinished at its deadline is dropped.

Every request of every task meets its deadline, for every choice of natural-number phases, if and
only if for every task $i$
$$\min_{(k, l) \in R_i} \ \sum_{j \le i}
  \frac{C_j}{l T_k} \left\lceil \frac{l T_k}{T_j} \right\rceil \le 1,$$
where $R_i$ is the set of scheduling points of $i$, the pairs $(k, l)$ of a task $k \le i$ and a
natural number $l$ with $1 \le l \le \lfloor T_i/T_k \rfloor$. For $n = 0$ both sides hold
vacuously.

By `sum_ceil_eq_demand_div`, the sum is the processor demand of the requests that the tasks
$j \le i$ make in $[0, l T_k)$ when all tasks are first requested at time $0$, divided by $l T_k$.
The proof for the discrete schedule that drops unfinished requests is derived here from
`critical_instant_theorem`.

Source: L. Sha, R. Rajkumar and J. P. Lehoczky, *Priority inheritance protocols: an approach to
real-time synchronization*, IEEE Transactions on Computers 39(9) (1990), 1175–1185, Section V,
Theorem 15 (not read; unverified), which credits the characterization to Lehoczky, Sha and Ding,
1989 (not read; unverified). -/
public theorem exact_rate_monotonic_schedulability_test (tasks : TaskSet (Fin n))
    (mono : Monotone fun i ↦ (tasks i).T) :
    (∀ φ : Fin n → ℕ,
      let phased : TaskSet (Fin n) := fun i ↦ { tasks i with phase := φ i }
      Feasible phased (produceSchedule phased fun i _ ↦ (phased i).T)) ↔
    ∀ i, (schedulingPoints tasks i).inf' (schedulingPoints_nonempty tasks i) (fun p ↦
      ∑ j ∈ Iic i, ((tasks j).C : ℚ) / (p.2 * (tasks p.1).T) *
        ⌈(p.2 * (tasks p.1).T : ℚ) / (tasks j).T⌉) ≤ 1 := by
  let A : TaskSet (Fin n) := fun i ↦ { tasks i with phase := 0 }
  have test (i : Fin n) : (schedulingPoints tasks i).inf' (schedulingPoints_nonempty tasks i)
      (fun p ↦ ∑ j ∈ Iic i, ((tasks j).C : ℚ) / (p.2 * (tasks p.1).T) *
        ⌈(p.2 * (tasks p.1).T : ℚ) / (tasks j).T⌉) ≤ 1 ↔
      ∃ p ∈ schedulingPoints A i, demand A i (p.2 * (A p.1).T) ≤ p.2 * (A p.1).T := by
    rw [inf'_le_iff]
    refine exists_congr fun p ↦ and_congr_right fun hp ↦ ?_
    have pos : 0 < p.2 * (tasks p.1).T :=
      Nat.mul_pos (mem_Icc.mp (mem_sigma.mp hp).2).1 (tasks p.1).hT
    have total := sum_ceil_eq A i (p.2 * (A p.1).T)
    rw [Nat.cast_mul] at total
    rw [total, div_le_one (by exact_mod_cast pos)]
    exact_mod_cast Iff.rfl
  simp only [test]
  constructor
  · intro feasible i
    obtain ⟨r, pos, short, fits⟩ :=
      exists_demand_le (A := A) (fun _ ↦ rfl) mono (feasible fun _ ↦ 0) i
    exact exists_schedulingPoint A pos short fits
  · intro points
    refine (critical_instant_theorem tasks (rate tasks) fun _ _ _ ↦ rfl).2 fun i ↦ ?_
    obtain ⟨p, hp, fits⟩ := points i
    obtain ⟨-, hl⟩ := mem_sigma.mp hp
    obtain ⟨one, le⟩ := mem_Icc.mp hl
    exact not_overflow_of_demand_le (A := A) (fun _ ↦ rfl) mono (Nat.mul_pos one (A p.1).hT)
      ((Nat.le_div_iff_mul_le (A p.1).hT).mp le) fits

end Cslib.Scheduling.RealTime
