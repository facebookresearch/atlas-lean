/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LoadBalancing.Unrelated
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Worked load-balancing assignments with machine-dependent processing times -/

open MathlibExt.GameTheory
open MathlibExt.GameTheory.LoadBalancing.Unrelated

private def asymmetric : Fin 2 → Fin 2 → ℝ := ![![2, 7], ![11, 3]]

-- Two collocated jobs each pay the whole load. The makespan is 10, not their combined cost 20.
example : let A : Fin 2 → Fin 2 := fun _ => 1
    jobCost asymmetric 0 A = 10 ∧ jobCost asymmetric 1 A = 10 ∧ makespan asymmetric A = 10 := by
  intro A
  have h₀ : load asymmetric A 0 = 0 := by
    norm_num [load, LoadBalancing.load, A, asymmetric, Finset.sum_filter, Fin.sum_univ_two]
  have h₁ : load asymmetric A 1 = 10 := by
    norm_num [load, LoadBalancing.load, A, asymmetric, Finset.sum_filter, Fin.sum_univ_two]
  refine ⟨h₁, h₁, ?_⟩
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    have h : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases h j with rfl | rfl
    · rw [h₀]; norm_num
    · rw [h₁]
  · rw [← h₁]
    exact Finset.le_sup' (load asymmetric A) (Finset.mem_univ 1)

-- Moving job 0 to machine 1 adds its destination time 7 to the incumbent load of 3.
example : jobCost asymmetric 0 (Function.update id 0 1) = 10 := by
  have hk : (1 : Fin 2) ≠ id 0 := by decide
  rw [jobCost, Function.update_self, load_update_destination _ _ _ _ hk]
  norm_num [load, LoadBalancing.load, asymmetric, Finset.sum_filter, Fin.sum_univ_two]

-- An off-diagonal processing time is not a job-independent weight or a machine-wide factor.
example : twoJobTimes (11 / 2) 0 0 = 1 ∧ twoJobTimes (11 / 2) 0 1 = 11 / 2 ∧
    twoJobTimes (11 / 2) 1 0 = 11 / 2 ∧ twoJobTimes (11 / 2) 1 1 = 1 := by
  norm_num [twoJobTimes]

-- The large equilibrium cost need not be an integer; its optimum is positively attained.
example : optimum (twoJobTimes (11 / 2)) = 1 ∧
    PotentialGame.IsPureNash (jobCost (twoJobTimes (11 / 2))) Fin.rev ∧
    makespan (twoJobTimes (11 / 2)) Fin.rev = 11 / 2 :=
  ⟨optimum_twoJobTimes (by norm_num), crossed_twoJobTimes _⟩

-- In contrast, when both jobs use machine 1, job 0 can leave for its empty fast machine.
example : ¬ PotentialGame.IsPureNash (jobCost (twoJobTimes 5)) (fun _ => 1) := by
  intro h
  have hx := (isPureNash_iff _ _).mp h 0 0 (by decide)
  norm_num [load, LoadBalancing.load, twoJobTimes, Finset.sum_filter, Fin.sum_univ_two] at hx

-- The parameter endpoint is allowed and, separately, a concrete large ratio is realized.
example : optimum (twoJobTimes 1) = 1 ∧ makespan (twoJobTimes 1) Fin.rev = 1 :=
  ⟨optimum_twoJobTimes le_rfl, (crossed_twoJobTimes 1).2⟩

example : ∃ (p : Fin 2 → Fin 2 → ℝ) (A : Fin 2 → Fin 2),
    (∀ i j, 0 ≤ p i j) ∧ 0 < optimum p ∧
      PotentialGame.IsPureNash (jobCost p) A ∧ 1000 < makespan p A / optimum p :=
  exists_twoJob_pureNash_ratio_gt 1000
