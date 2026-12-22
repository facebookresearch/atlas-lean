/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.SingleMachine.CompletionTime
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Total completion time by position on a single machine

On one machine, with all jobs available at time `0` and run in the order of a schedule without
idle time or preemption, the sum of the completion times is the total weighted completion time
with unit weights, and it equals the sum over the positions `k` of the schedule of `n - k + 1`
times the processing time of the job in position `k`, where `n` is the number of jobs.

## Main statements

* `Cslib.Scheduling.SingleMachine.sum_completionTime_eq_sum_length_sub_mul`: for a schedule `σ`
  of all jobs, the sum of the completion times equals the total weighted completion time with
  unit weights and the position-weighted sum of the processing times.

## Conventions

* The schedule `(j₁, …, jₙ)` is a list `σ` with `IsSchedule σ`, and `n` is `σ.length`.
* `Cⱼ` is `completionTime p σ j`, and `∑ⱼ Cⱼ` is `∑ j, completionTime p σ j`.
* Positions are counted from `0`: position `k : Fin σ.length` is position `k + 1` above, its
  coefficient `n - (k + 1) + 1` is `σ.length - k`, and its job's processing time is `p σ[k]`.

## References

* As stated on the repository page [Total completion time as a position-weighted
  sum](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/ComputerScience/greedy-algorithms-and-matroids/single-machine-scheduling/total-completion-time-by-position.md),
  which credits N. Shakhlevich, *Scheduling: Models and Algorithms* (Handout 2, "Single machine
  problems", Section 1, pp. 1–2) (not read; unverified)
-/

public section

namespace Cslib.Scheduling.SingleMachine

variable {J R : Type*} [DecidableEq J]

-- Along a list without repeated jobs, the completion times sum to the processing times, each
-- weighted by the number of positions from its job to the end of the list.
private theorem sum_map_completionTime [Semiring R] (p : J → R) {l : List J} (hl : l.Nodup) :
    (l.map (completionTime p l)).sum =
      ∑ k : Fin l.length, ((l.length - k : ℕ) : R) * p l[k] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    have hmap : t.map (completionTime p (a :: t)) = t.map fun j => p a + completionTime p t j :=
      List.map_congr_left fun j hj =>
        completionTime_cons_of_ne p t fun h => hl.1 (h ▸ hj)
    rw [List.map_cons, List.sum_cons, completionTime_cons_self, hmap, List.sum_map_add, ih hl.2]
    change _ = ∑ k : Fin (t.length + 1), ((t.length + 1 - k : ℕ) : R) * p (a :: t)[k]
    rw [Fin.sum_univ_succ]
    simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, Fin.getElem_fin,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.sub_zero, Nat.cast_add, Nat.cast_one,
      List.getElem_cons_zero, Fin.val_succ, Nat.reduceSubDiff, List.getElem_cons_succ, add_mul,
      one_mul]
    exact (add_left_comm _ _ _).trans (add_assoc _ _ _).symm

/-- **Total completion time as a position-weighted sum.** Let $(j_1, \ldots, j_n)$ be a
single-machine schedule of all $n$ jobs of a finite set, each job $j$ having a processing time
$p_j$. All jobs are available at time $0$, and the machine runs the jobs in that order from
time $0$, without idle time or preemption, so that the completion time $C_j$ of job $j$ is the
sum of the processing times of the jobs up to and including $j$ in the schedule. Then

$$\sum_j C_j = \sum_{k=1}^{n} (n - k + 1)\, p_{j_k}.$$

The left-hand side is the total weighted completion time $\sum_j w_j C_j$ with every weight $w_j$
equal to $1$. The coefficient of $p_{j_k}$ on the right depends on the position $k$ of the job,
not on its identity. When there are no jobs, both sides are $0$.

The page states this for processing times $p_j \ge 0$; here they may lie in any semiring, such as
$\mathbb{N}$ or $\mathbb{R}$, and need not be nonnegative.

Source: as stated on the repository page [Total completion time as a position-weighted
sum](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/ComputerScience/greedy-algorithms-and-matroids/single-machine-scheduling/total-completion-time-by-position.md),
which credits N. Shakhlevich, *Scheduling: Models and Algorithms* (Handout 2, "Single machine
problems", Section 1, pp. 1–2) (not read; unverified). -/
theorem sum_completionTime_eq_sum_length_sub_mul [Fintype J] [Semiring R] (p : J → R)
    {σ : List J} (hσ : IsSchedule σ) :
    totalWeightedCompletionTime p (fun _ => 1) σ = ∑ j, completionTime p σ j ∧
      ∑ j, completionTime p σ j = ∑ k : Fin σ.length, ((σ.length - k : ℕ) : R) * p σ[k] := by
  have hw : totalWeightedCompletionTime p (fun _ => 1) σ = ∑ j, completionTime p σ j := by
    simp [totalWeightedCompletionTime]
  refine ⟨hw, ?_⟩
  rw [← hw, totalWeightedCompletionTime_eq_sum_map p _ hσ]
  simpa using sum_map_completionTime p hσ.1

end Cslib.Scheduling.SingleMachine
