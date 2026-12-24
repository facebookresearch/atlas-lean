/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StripIntervals
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Migratory preemptive schedules and the two makespan lower bounds

Jobs are independent, all released at zero, and execute at unit speed. A piece specifies
an original job, a processor and a half-open time interval. A job may resume on a different
processor, but two of its own pieces may never run at the same time. Competing schedules
are arbitrary finite collections of such pieces, not only schedules produced by wrapping.
-/

@[expose] public section

namespace Cslib.Scheduling.McNaughton

open Finset

/-- **One timed piece of an original job.** Use the half-open interval from `start` to
`stop` on `machine`. Feasible schedules emit only positive-length pieces.

Source: M. Thammawichai and E. C. Kerrigan, *Feedback Scheduling for Energy-Efficient Real-Time
Homogeneous Multiprocessor Systems*, arXiv:1606.02635v1 (2016), [§III, Algorithm 1, pp.
3–4](https://arxiv.org/pdf/1606.02635v1#page=3), for explicit intervals on identical processors. -/
structure Piece (n m : ℕ) (K : Type*) where
  /-- **Job index.** Pieces with the same original job may not execute simultaneously.

Source: M. Thammawichai and E. C. Kerrigan, *Feedback Scheduling for Energy-Efficient Real-Time
Homogeneous Multiprocessor Systems*, arXiv:1606.02635v1 (2016), [Algorithm
1](https://arxiv.org/pdf/1606.02635v1#page=3). -/
  job : Fin n
  /-- **Processor index.** One original processor executes a piece from start to stop.

Source: M. Thammawichai and E. C. Kerrigan, *Feedback Scheduling for Energy-Efficient Real-Time
Homogeneous Multiprocessor Systems*, arXiv:1606.02635v1 (2016), [Algorithm
1](https://arxiv.org/pdf/1606.02635v1#page=3). -/
  machine : Fin m
  /-- **Inclusive local starting time.** Zero is an allowed start.

Source: M. Thammawichai and E. C. Kerrigan, *Feedback Scheduling for Energy-Efficient Real-Time
Homogeneous Multiprocessor Systems*, arXiv:1606.02635v1 (2016), [Fig.
1](https://arxiv.org/pdf/1606.02635v1#page=4). -/
  start : K
  /-- **Exclusive local finishing time.** Another piece can start at this endpoint.

Source: M. Thammawichai and E. C. Kerrigan, *Feedback Scheduling for Energy-Efficient Real-Time
Homogeneous Multiprocessor Systems*, arXiv:1606.02635v1 (2016), [Fig.
1](https://arxiv.org/pdf/1606.02635v1#page=4). -/
  stop : K
  deriving DecidableEq, Repr

variable {n m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Total time supplied to a job.** Add the lengths of all its pieces, regardless of
which machine supplied the service. A job with empty support receives zero.

Source: unit-speed service model for McNaughton's rule in M. Thammawichai and E. C. Kerrigan,
*Feedback Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [Algorithm 1](https://arxiv.org/pdf/1606.02635v1#page=3). Reference:
R. McNaughton, *Scheduling with Deadlines and Loss Functions*, Management Science 6(1) (1959),
1–12, doi:10.1287/mnsc.6.1.1 (not read; unverified). -/
def service (S : Finset (Piece n m K)) (i : Fin n) : K :=
  ∑ s ∈ S.filter (fun s => s.job = i), (s.stop-s.start)

/-- **Feasibility by a deadline.** Every job gets exactly its required amount and every
piece lies in `[0,T)`, with positive duration. Distinct pieces sharing a machine *or a
job* must occupy disjoint half-open intervals. No order of the pieces is assumed.

Source: identical-processor nonoverlap in M. Thammawichai and E. C. Kerrigan, *Feedback
Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [§III and Fig. 1](https://arxiv.org/pdf/1606.02635v1#page=4); all
jobs here are available at zero. -/
def ValidAt (p : Fin n → K) (S : Finset (Piece n m K)) (T : K) :=
  0 ≤ T ∧ (∀ s ∈ S, 0 ≤ s.start ∧ s.start < s.stop ∧ s.stop ≤ T) ∧
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (s.machine = t.machine ∨ s.job = t.job) →
      s.stop ≤ t.start ∨ t.stop ≤ s.start) ∧ ∀ i, service S i = p i

/-- **Longest job, with zero as the empty bound.** Job lengths need not be ordered;
zero-length jobs do not affect this maximum.

Source: single-job lower bound derived here for the unit-speed schedules of M. Thammawichai and
E. C. Kerrigan, *Feedback Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor
Systems*, arXiv:1606.02635v1 (2016), [§III](https://arxiv.org/pdf/1606.02635v1#page=3). -/
def longest (p : Fin n → K) := (List.ofFn p).foldr max 0

/-- **The optimal horizon candidate.** Take the greater of the longest processing time
and the total work divided by the number of identical machines. The solver theorem
requires at least one machine and nonnegative processing times.

Source: McNaughton's 1959 wraparound rule, as described by M. Thammawichai and E. C. Kerrigan,
*Feedback Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [Algorithm 1, pp. 3–4](https://arxiv.org/pdf/1606.02635v1#page=3);
sharpness is proved here. Reference: R. McNaughton, *Scheduling with Deadlines and Loss
Functions*, Management Science 6(1) (1959), 1–12, doi:10.1287/mnsc.6.1.1 (not read; unverified). -/
def horizon (p : Fin n → K) (m : ℕ) := max (longest p) ((∑ i, p i) / (m : K))

omit [IsStrictOrderedRing K] in
/-- **Longest-job budget criterion.** A deadline bounds the longest job precisely if
it is nonnegative and bounds each original job duration.

Source: elementary lower bound in the setting of M. Thammawichai and E. C. Kerrigan, *Feedback
Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [§III](https://arxiv.org/pdf/1606.02635v1#page=3); proved here. -/
theorem longest_le_iff (p : Fin n → K) (T : K) : longest p ≤ T ↔ 0 ≤ T ∧ ∀ i, p i ≤ T := by
  have all (l : List K) : l.foldr max 0 ≤ T ↔ 0 ≤ T ∧ ∀ x ∈ l, x ≤ T := by
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.foldr_cons,max_le_iff,ih,List.forall_mem_cons]; tauto
  simpa [longest] using all (List.ofFn p)

private theorem fiber_le {p : Fin n → K} {S : Finset (Piece n m K)} {T : K} (legal : ValidAt p S T)
    (F : Finset (Piece n m K)) (sub : F ⊆ S)
    (same : ∀ s ∈ F, ∀ t ∈ F, s.machine = t.machine ∨ s.job = t.job) :
    ∑ s ∈ F, (s.stop-s.start) ≤ T := by
  have bound := StripIntervals.sum_lengths_le F Piece.start Piece.stop legal.1
    (fun s ms => legal.2.1 s (sub ms))
    (fun s ms t mt diff => legal.2.2.1 s (sub ms) t (sub mt) diff (same s ms t mt))
  simpa using bound

/-- **Both resource lower bounds for any feasible schedule.** Each individual job
requires at least its processing time in wall-clock time, and all work fits in the
aggregate processor capacity. The proof allows arbitrarily many pieces per job.

Source: derived here from the nonoverlap constraints of M. Thammawichai and E. C. Kerrigan,
*Feedback Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [§III](https://arxiv.org/pdf/1606.02635v1#page=3), independently of
the wrap construction. -/
theorem capacity_bounds {p : Fin n → K} {S : Finset (Piece n m K)} {T : K} (h : ValidAt p S T) :
    (∀ i, p i ≤ T) ∧ (∑ i, p i) ≤ (m : K) * T := by
  constructor
  · intro i; rw [← h.2.2.2 i]; apply fiber_le h _ (filter_subset ..)
    intro s hs t ht; exact Or.inr ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm)
  · have group {k : ℕ} (f : Piece n m K → Fin k) :
        (∑ j, ∑ s ∈ S.filter (fun s => f s = j), (s.stop-s.start)) = ∑ s ∈ S, (s.stop-s.start) := by
      simp only [sum_filter]; rw [sum_comm]; simp
    have work : (∑ i, p i) = ∑ s ∈ S, (s.stop-s.start) := by
      simp_rw [← h.2.2.2]; exact group Piece.job
    rw [work,← group Piece.machine]; calc
      _ ≤ ∑ _j : Fin m, T := by
        apply sum_le_sum; intro j _; apply fiber_le h _ (filter_subset ..)
        intro s hs t ht; exact Or.inl ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm)
      _ = _ := by simp [nsmul_eq_mul]

/-- **Sharp lower bound candidate cannot be beaten.** This uses both the no-parallel-job
constraint and the at-most-one-job-per-machine constraint; a mere aggregate load bound
would not suffice for a long job.

Source: lower bound proved here for schedules of the form in M. Thammawichai and E. C. Kerrigan,
*Feedback Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [§III](https://arxiv.org/pdf/1606.02635v1#page=3). -/
theorem lower_bound {p : Fin n → K} {S : Finset (Piece n m K)} {T : K} (hm : 0 < m)
    (h : ValidAt p S T) : horizon p m ≤ T := by
  obtain ⟨one,all⟩ := capacity_bounds h
  exact max_le ((longest_le_iff p T).mpr ⟨h.1,one⟩)
    ((div_le_iff₀ (by exact_mod_cast hm : (0 : K) < m)).mpr (mul_comm (m : K) T ▸ all))


omit [IsStrictOrderedRing K] in
/-- **Two pieces running at the same instant cannot share a machine or a job.** Use
half-open intervals: a handoff at a common endpoint never creates simultaneous execution.
This property does not require the pieces to occur in any particular input order.

Source: safety condition for timed assignments in M. Thammawichai and E. C. Kerrigan, *Feedback
Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [§III, Algorithm 1](https://arxiv.org/pdf/1606.02635v1#page=3);
derived here from pairwise disjointness. -/
theorem ValidAt.concurrent {p : Fin n → K} {S : Finset (Piece n m K)} {T : K} (v : ValidAt p S T)
    {s t : Piece n m K} (ms : s ∈ S) (mt : t ∈ S) (ne : s ≠ t) {u : K}
    (hs : s.start ≤ u ∧ u < s.stop) (ht : t.start ≤ u ∧ u < t.stop) :
    s.machine ≠ t.machine ∧ s.job ≠ t.job := by
  have dis : ¬ (s.machine = t.machine ∨ s.job = t.job) := by
    intro shared; rcases v.2.2.1 s ms t mt ne shared with h | h
    · exact (hs.2.not_ge (h.trans ht.1))
    · exact (ht.2.not_ge (h.trans hs.1))
  exact not_or.mp dis

end Cslib.Scheduling.McNaughton
