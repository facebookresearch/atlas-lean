/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Preorder.Chain
import Mathlib.MeasureTheory.Measure.Real

/-! # Total idle time covered by a precedence chain -/

@[expose] public section

open Set MeasureTheory

namespace Cslib.Algorithms.Lean.Parallel

variable {T : Type*} [Fintype T] [Nonempty T] {m : ℕ}

/-- **Latest task finish.** For a finite nonempty task set, take the maximum of the real
start times plus the corresponding durations.

Source: R. L. Graham, *Bounds on Multiprocessing Timing Anomalies*, SIAM Journal on Applied
Mathematics 17(2), March 1969 journal version, pp. 416–429, §3, proof of Theorem 1, p. 420,
inequality (2) (not read; unverified). -/
noncomputable def latestFinish (s p : T → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => s j + p j

/-- **Idle times of one processor.** From the half-open interval from zero to the latest
finish of a finite nonempty family of tasks, remove each interval $[s(j),s(j)+p(j))$ for
which the assigned processor is $i$. A zero-duration task occupies no time.

Source: R. L. Graham, *Bounds on Multiprocessing Timing Anomalies*, SIAM Journal on Applied
Mathematics 17(2), March 1969 journal version, pp. 416–429, §3, proof of Theorem 1, p. 420,
inequality (2) (not read; unverified). -/
noncomputable def processorIdleTimes (s p : T → ℝ) (cpu : T → Fin m) (i : Fin m) : Set ℝ :=
  Ico 0 (latestFinish s p) \ ⋃ j : T, ⋃ (_ : cpu j = i), Ico (s j) (s j + p j)

private theorem idle_time_le_of_cover (s p : T → ℝ) (cpu : T → Fin m) (hp : ∀ j, 0 ≤ p j)
    (jobs : Finset T) (cover : ∀ i, ∀ t ∈ processorIdleTimes s p cpu i,
      ∃ j ∈ jobs, t ∈ Ico (s j) (s j + p j)) :
    ∑ i, volume.real (processorIdleTimes s p cpu i) ≤ ((m : ℝ) - 1) * ∑ j ∈ jobs, p j := by
  have each (i : Fin m) : volume.real (processorIdleTimes s p cpu i) ≤
      ∑ j ∈ jobs, if cpu j = i then 0 else p j := by
    let other := jobs.filter fun j => cpu j ≠ i
    let run (j : T) := Ico (s j) (s j + p j)
    have sub : processorIdleTimes s p cpu i ⊆ ⋃ j ∈ other, run j := by
      intro t ht
      obtain ⟨j, hj, h⟩ := cover i t ht
      have ne : cpu j ≠ i := fun e => ht.2 (mem_iUnion₂.mpr ⟨j, e, h⟩)
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, ne⟩, h⟩
    have hfin : volume (⋃ j ∈ other, run j) ≠ ⊤ :=
      measure_biUnion_ne_top (f := run) other.finite_toSet fun _ _ => measure_Ico_lt_top.ne
    apply (measureReal_mono (μ := volume) sub hfin).trans
    apply (measureReal_biUnion_finset_le other run).trans
    unfold other
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum fun j _ => by
      by_cases h : cpu j = i <;> simp [run, h, Real.volume_real_Ico, hp j]
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => each i).trans
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp_rw [show ∀ i : Fin m, (if cpu j = i then 0 else p j) = p j - if cpu j = i then p j else 0
    from fun i => by split <;> simp]
  simp [Finset.sum_sub_distrib, sub_mul]

/-- **An idle-covering chain bounds total idle time.** A nonempty finite set of tasks with a
strict partial order runs on $m \ge 1$ processors. Each task occupies its assigned processor on
$[s(j),s(j)+p(j))$ with nonnegative real start and duration. Tasks on one processor have
disjoint intervals, and each predecessor finishes no later than its successor starts.

Suppose a nonempty chain of distinct tasks has a task running whenever any processor is idle
between zero and the latest finish, excluding the finish itself. The sum over processors of
the lengths of their idle sets is at most $m-1$ times the sum of the chain's durations.
Lengths are real Lebesgue measures, additive on the disjoint half-open pieces. The underscored
hypotheses retain the scheduling and chain conditions; the estimate itself only needs coverage
and nonnegative durations.

Source: R. L. Graham, *Bounds on Multiprocessing Timing Anomalies*, SIAM Journal on Applied
Mathematics 17(2), March 1969 journal version, pp. 416–429, §3, proof of Theorem 1, p. 420,
inequality (2) (not read; unverified). -/
theorem idle_time_le_of_covering_chain (r : T → T → Prop) [_order : IsStrictOrder T r]
    (_hm : 0 < m) (s p : T → ℝ) (cpu : T → Fin m) (_hs : ∀ j, 0 ≤ s j) (hp : ∀ j, 0 ≤ p j)
    (_machine : ∀ u v, u ≠ v → cpu u = cpu v →
      Disjoint (Ico (s u) (s u + p u)) (Ico (s v) (s v + p v)))
    (_precedence : ∀ u v, r u v → s u + p u ≤ s v)
    (chain : Finset T) (_hne : chain.Nonempty) (_hchain : IsChain r (chain : Set T))
    (cover : ∀ i, ∀ t ∈ processorIdleTimes s p cpu i,
      ∃ j ∈ chain, t ∈ Ico (s j) (s j + p j)) :
    ∑ i, volume.real (processorIdleTimes s p cpu i) ≤ ((m : ℝ) - 1) * ∑ j ∈ chain, p j :=
  idle_time_le_of_cover s p cpu hp chain cover

end Cslib.Algorithms.Lean.Parallel
