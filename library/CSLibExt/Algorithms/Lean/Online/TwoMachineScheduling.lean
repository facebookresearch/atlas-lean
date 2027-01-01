/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.ListScheduling
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Online scheduling on two machines: 3/2 is the best deterministic factor

Jobs arrive one at a time and each is put at once on one of two identical machines, without knowing
the jobs to come; the cost is the makespan, the larger of the two total loads, compared with the
makespan of a schedule $\tau$ of the same jobs. A deterministic online rule chooses the machine of a
job from the jobs that came before, where they were put, and the job itself. Every such rule is
beaten by a factor $3/2$ on the jobs $1, 1$ or on the jobs $1, 1, 2$, and list scheduling, which
puts every job on the less loaded machine, is never beaten by more (`listSchedule_approx` with two
machines, checked in the tests): it is the best deterministic online rule on two machines. A rule
drawn at random among finitely many deterministic rules is beaten by a factor $4/3$ on average on
one of the same inputs.

* `Rule`, `run`, `schedule`: a deterministic online rule, its placements and its schedule.
* `exists_mul_makespan_le`: for every deterministic online rule, on the jobs $1, 1$ or on the jobs
  $1, 1, 2$, some schedule $\tau$ of the same jobs has a makespan at most $2/3$ of the rule's.
* `exists_mul_makespan_le_mean`: for every law with finitely many deterministic online rules, on the
  jobs $1, 1$ or on the jobs $1, 1, 2$, some schedule $\tau$ of the same jobs has a makespan at most
  $3/4$ of the mean makespan of the rules.

**Reading.** A rule that puts the first two jobs of size $1$ together has makespan $2$ against $1$;
a rule that separates them has makespan $3$ after a job of size $2$, against $2$. A random rule that
puts the second job with the first with probability $1/3$, and the job of size $2$ on the less
loaded machine, has the mean makespans $4/3$ and $8/3$, against $1$ and $2$ (tests).

## References

* U. Faigle, W. Kern and G. Turán, *On the performance of on-line algorithms for partition
  problems*, Acta Cybernetica 9 (1989).
* Y. Bartal, A. Fiat, H. Karloff and R. Vohra, *New algorithms for an ancient scheduling problem*,
  Journal of Computer and System Sciences 51 (1995).
* R. L. Graham, *Bounds for certain multiprocessing anomalies*, Bell System Technical Journal 45
  (1966).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.TwoMachineScheduling

open Cslib.Algorithms.Lean.Scheduling

/-- **A deterministic online rule on two machines: the machine of a job may depend on the jobs that
came before, on where they were put, and on the job itself.** A rule gives, for the list of the
earlier jobs with the machines they were put on and for the size of the new job, the machine of the
new job, $0$ or $1$. At the first job the list is empty.

Source: introduced here, as notation, for the online model of U. Faigle, W. Kern and G. Turán, *On
the performance of on-line algorithms for partition problems*, Acta Cybernetica 9 (1989). -/
abbrev Rule := List (ℕ × Fin 2) → ℕ → Fin 2

/-- **The placements of a rule.** From the list of the jobs already placed with their machines and
the sizes of the jobs to come, the rule places each job in turn and adds it, with its machine, to
the list.

Source: introduced here, as notation. -/
def run (r : Rule) : List (ℕ × Fin 2) → List ℕ → List (ℕ × Fin 2)
  | past, [] => past
  | past, p :: ps => run r (past ++ [(p, r past p)]) ps

/-- **The schedule a rule produces.** For a rule and the sizes of the jobs in their order of
arrival, the jobs of each machine, in their order of arrival.

Source: introduced here, as notation. -/
def schedule (r : Rule) (J : List ℕ) : Fin 2 → List ℕ :=
  fun i => ((run r [] J).filter (·.2 = i)).map (·.1)

-- The two schedules of the jobs `1, 1` and `1, 1, 2` used for comparison.
private lemma isScheduleOf_small :
    IsScheduleOf (![[1], [1]] : Fin 2 → List ℕ) [1, 1] ∧
      makespan (![[1], [1]] : Fin 2 → List ℕ) = 1 ∧
      IsScheduleOf (![[1, 1], [2]] : Fin 2 → List ℕ) [1, 1, 2] ∧
        makespan (![[1, 1], [2]] : Fin 2 → List ℕ) = 2 := by
  refine ⟨?_, by decide, ?_, by decide⟩ <;>
  · unfold IsScheduleOf
    rw [Fin.sum_univ_two]
    decide

-- The makespans on the jobs `1, 1` and `1, 1, 2`, by the machines the rule chooses.
private lemma makespan_schedule (r : Rule) :
    (makespan (schedule r [1, 1]) = if r [] 1 = r [(1, r [] 1)] 1 then 2 else 1) ∧
    (if r [] 1 = r [(1, r [] 1)] 1 then 2 else 3) ≤ makespan (schedule r [1, 1, 2]) := by
  unfold schedule
  rw [run, run, run, run, run, run, run]
  simp only [List.nil_append, List.cons_append]
  generalize r [] 1 = a
  generalize r [(1, a)] 1 = b
  generalize r [(1, a), (1, b)] 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- **For every deterministic online rule on two machines, on the jobs $1, 1$ or on the jobs
$1, 1, 2$, some schedule $\tau$ of the same jobs has a makespan at most $2/3$ of the rule's.** Let a
rule choose the machine of each job from the earlier jobs and their machines. Then for the jobs
$1, 1$ or for the jobs $1, 1, 2$, arriving in this order, there is a schedule $\tau$ of the same
jobs on two machines whose makespan $M$ satisfies $3M \le 2C$, where $C$ is the makespan of the
rule's schedule.

Source: in substance, U. Faigle, W. Kern and G. Turán, *On the performance of on-line algorithms for
partition problems*, Acta Cybernetica 9 (1989). Derived here: the statement in this form. -/
theorem exists_mul_makespan_le (r : Rule) :
    ∃ J ∈ ({[1, 1], [1, 1, 2]} : Finset (List ℕ)), ∃ τ : Fin 2 → List ℕ,
      IsScheduleOf τ J ∧ 3 * makespan τ ≤ 2 * makespan (schedule r J) := by
  obtain ⟨h2, h3⟩ := makespan_schedule r
  by_cases h : r [] 1 = r [(1, r [] 1)] 1
  · refine ⟨[1, 1], by simp, ![[1], [1]], isScheduleOf_small.1, ?_⟩
    rw [h2, ite_eq_left h]
    decide
  · refine ⟨[1, 1, 2], by simp, ![[1, 1], [2]], isScheduleOf_small.2.2.1, ?_⟩
    rw [ite_eq_right h] at h3
    have : makespan (![[1, 1], [2]] : Fin 2 → List ℕ) = 2 := isScheduleOf_small.2.2.2
    omega

/-- **For every law with finitely many deterministic online rules on two machines, on the jobs
$1, 1$ or on the jobs $1, 1, 2$, some schedule $\tau$ of the same jobs has a makespan at most $3/4$
of the mean makespan of the rules.** Let finitely many deterministic online rules $r_i$ have the
weights $w_i \ge 0$ with $\sum_i w_i = 1$. Then for the jobs $1, 1$ or for the jobs $1, 1, 2$ there
is a schedule $\tau$ of the same jobs on two machines whose makespan $M$ satisfies
$4M \le 3 \sum_i w_i C_i$, where $C_i$ is the makespan of the schedule of the rule $r_i$.

Source: in substance, Y. Bartal, A. Fiat, H. Karloff and R. Vohra, *New algorithms for an ancient
scheduling problem*, Journal of Computer and System Sciences 51 (1995). Derived here: the statement
in this form. -/
theorem exists_mul_makespan_le_mean {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (r : ι → Rule) :
    ∃ J ∈ ({[1, 1], [1, 1, 2]} : Finset (List ℕ)), ∃ τ : Fin 2 → List ℕ,
      IsScheduleOf τ J ∧ 4 * (makespan τ : ℝ) ≤ 3 * ∑ i, w i * makespan (schedule (r i) J) := by
  -- the weight of the rules that put the second job with the first
  set s : ι → ℝ := fun i => if r i [] 1 = r i [(1, r i [] 1)] 1 then 1 else 0
  set q := ∑ i, w i * s i
  have h2 : ∑ i, w i * (makespan (schedule (r i) [1, 1]) : ℝ) = 1 + q := by
    have : ∀ i, w i * (makespan (schedule (r i) [1, 1]) : ℝ) = w i + w i * s i := by
      intro i
      rw [(makespan_schedule (r i)).1]
      simp only [s]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, hw1]
  have h3 : 3 - q ≤ ∑ i, w i * (makespan (schedule (r i) [1, 1, 2]) : ℝ) := by
    have : ∀ i, 3 * w i - w i * s i ≤ w i * (makespan (schedule (r i) [1, 1, 2]) : ℝ) := by
      intro i
      have h := (makespan_schedule (r i)).2
      simp only [s]
      split_ifs with hc
      · rw [ite_eq_left hc] at h
        have : (2 : ℝ) ≤ makespan (schedule (r i) [1, 1, 2]) := by exact_mod_cast h
        nlinarith [hw i]
      · rw [ite_eq_right hc] at h
        have : (3 : ℝ) ≤ makespan (schedule (r i) [1, 1, 2]) := by exact_mod_cast h
        nlinarith [hw i]
    calc 3 - q = ∑ i, (3 * w i - w i * s i) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw1]
          ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => this i
  by_cases hq : 1 / 3 ≤ q
  · refine ⟨[1, 1], by simp, ![[1], [1]], isScheduleOf_small.1, ?_⟩
    have : makespan (![[1], [1]] : Fin 2 → List ℕ) = 1 := isScheduleOf_small.2.1
    rw [this, h2]
    push_cast
    linarith
  · refine ⟨[1, 1, 2], by simp, ![[1, 1], [2]], isScheduleOf_small.2.2.1, ?_⟩
    have : makespan (![[1, 1], [2]] : Fin 2 → List ℕ) = 2 := isScheduleOf_small.2.2.2
    rw [this]
    push_cast
    linarith

end Cslib.Algorithms.Lean.Online.TwoMachineScheduling
