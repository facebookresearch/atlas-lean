/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.TwoMachineScheduling
import Mathlib.Tactic.NormNum

/-!
# Tests for online scheduling on two machines

* The rule that puts every job on the first machine has makespan $2$ on the jobs $1, 1$, against the
  makespan $1$ of the best schedule.
* The rule that alternates the machines separates the first two jobs and has makespan $3$ on the
  jobs $1, 1, 2$, against $2$.
* The rule that puts the jobs of size $1$ on the first machine and the others on the second has
  makespan $2$ on both inputs; drawn with probability $1/3$, against the alternating rule with
  probability $2/3$, it gives the mean makespans $4/3$ on $1, 1$ and $8/3$ on $1, 1, 2$.

* On two machines, list scheduling has a makespan at most $3/2$ of that of every schedule of the same
  jobs, by the bound $2 - 1/m$ of list scheduling on $m$ machines.

The last example holds for every list of jobs and every schedule of it; the others have no
hypothesis.
-/

namespace CSLibExtTest.Algorithms.Lean.Online.TwoMachineScheduling

open Cslib.Algorithms.Lean.Scheduling Cslib.Algorithms.Lean.Online.TwoMachineScheduling

/-- The rule that puts every job on the first machine. -/
def firstMachine : Rule := fun _ _ => 0

/-- The rule that alternates the machines. -/
def alternate : Rule := fun past _ => if past.length % 2 = 0 then 0 else 1

/-- The rule that puts the jobs of size $1$ on the first machine and the others on the second. -/
def bySize : Rule := fun _ p => if p = 1 then 0 else 1

/-- The rule that puts every job on the first machine has makespan $2$ on the jobs $1, 1$, against
the makespan $1$ of the best schedule. -/
example : makespan (schedule firstMachine [1, 1]) = 2 ∧
    makespan (![[1], [1]] : Fin 2 → List ℕ) = 1 := by
  decide

/-- The rule that alternates the machines has makespan $3$ on the jobs $1, 1, 2$, against $2$. -/
example : makespan (schedule alternate [1, 1, 2]) = 3 ∧
    makespan (![[1, 1], [2]] : Fin 2 → List ℕ) = 2 := by
  decide

/-- Drawn with probability $1/3$, against the alternating rule with probability $2/3$, the rule by
size gives the mean makespans $4/3$ on $1, 1$ and $8/3$ on $1, 1, 2$. -/
example : ∑ i, (![1 / 3, 2 / 3] : Fin 2 → ℝ) i *
      (makespan (schedule ((![bySize, alternate] : Fin 2 → Rule) i) [1, 1]) : ℝ) = 4 / 3 ∧
    ∑ i, (![1 / 3, 2 / 3] : Fin 2 → ℝ) i *
      (makespan (schedule ((![bySize, alternate] : Fin 2 → Rule) i) [1, 1, 2]) : ℝ) = 8 / 3 := by
  have h1 : makespan (schedule bySize [1, 1]) = 2 := by decide
  have h2 : makespan (schedule alternate [1, 1]) = 1 := by decide
  have h3 : makespan (schedule bySize [1, 1, 2]) = 2 := by decide
  have h4 : makespan (schedule alternate [1, 1, 2]) = 3 := by decide
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    h1, h2, h3, h4]
  norm_num

/-- On two machines, list scheduling has a makespan at most $3/2$ of that of every schedule of the
same jobs. -/
example (J : List ℕ) (τ : Fin 2 → List ℕ) (hτ : IsScheduleOf τ J) :
    2 * makespan (listSchedule 2 J).ret ≤ 3 * makespan τ := by
  simpa using listSchedule_approx (m := 2) J τ hτ

end CSLibExtTest.Algorithms.Lean.Online.TwoMachineScheduling
