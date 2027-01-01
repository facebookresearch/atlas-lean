/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTimeMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Tests that preemption does not decrease the weighted sum of completion times -/

namespace MetaMathlibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTime

open PreemptiveWeightedCompletionTime SchedulingToMinimizeWeightedCompletionTime

example (m : ℕ) (hm : 2 ≤ m) :
    preemptiveParallelFixedMachinesWeightedCompletionTimeDec m ∈ Cslib.Complexity.NP :=
  preemptiveParallelFixedMachinesWeightedCompletionTime_mem_NP m hm

/-- Two processors, three tasks of length `2` and weight `1`, and bound `k`. With preemption the
tasks can all end by time `3`, without it only by time `4`. -/
private abbrev three (k : ℕ) : SchedulingToMinimizeWeightedCompletionTimeInstance :=
  (2, [(2, 1), (2, 1), (2, 1)], k)

/-- The second task runs at times `0` and `2`, and the tasks end at `2`, `3` and `3`. -/
private theorem three_feasible : PreemptiveWeightedCompletionTimeFeasible (three 8) := by
  refine ⟨![[(0, 2)], [(0, 1), (2, 1)], [(1, 2)]], by unfold IsPreemptiveSubdivision; decide,
    fun u => ?_, by decide⟩
  change ∑ t : Fin 3, _ ≤ 2
  simp only [Fin.sum_univ_three, Matrix.cons_val, List.countP_cons, List.countP_nil,
    decide_eq_true_eq]
  split_ifs <;> omega

/-- The same bound is met without preemption. -/
example : SchedulingToMinimizeWeightedCompletionTimeFeasible (three 8) :=
  (preemptiveWeightedCompletionTimeFeasible_iff _).mp three_feasible

/-- No preemptive schedule meets the bound `7`: without preemption all three tasks would run at
time `1`. -/
example : ¬ PreemptiveWeightedCompletionTimeFeasible (three 7) := by
  rw [preemptiveWeightedCompletionTimeFeasible_iff]
  rintro ⟨σ, hrun, hK⟩
  change ∑ t : Fin 3, _ ≤ 7 at hK
  have hall : running (three 7) σ 1 = Finset.univ := by
    refine Finset.filter_eq_self.mpr fun t _ => ?_
    simp only [Fin.sum_univ_three, taskLength, weight, List.get] at hK
    fin_cases t <;> simp [taskLength] <;> omega
  have h := hrun 1
  rw [hall] at h
  exact absurd h (by decide)

/-- With no processor, tasks of length `0` still complete at `0`. -/
example : PreemptiveWeightedCompletionTimeFeasible (0, [(0, 1)], 0) :=
  (preemptiveWeightedCompletionTimeFeasible_iff _).mpr
    ⟨fun _ => 0, fun u => by simp [running, taskLength],
      by simp [weightedCompletionTime, taskLength]⟩

#print axioms preemptiveParallelFixedMachinesWeightedCompletionTime_mem_NP

end MetaMathlibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTime
