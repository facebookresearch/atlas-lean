/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.ClonalFitness
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for density ranking and quadratic reconstruction

A pair with an extinct strategy, a stationary clonal trajectory, and exact fits and ties
for small samples.
-/

namespace DomainsTest.Biology.Ecology.ClonalFitness

open Domains.Biology.Ecology.EvolutionaryFitnessRanking Filter MeasureTheory Topology

-- The zero density is not a valid denominator, even with zero numerator.
example : ¬DensityBetter (fun _ _ ↦ 0) true false := by
  rintro ⟨U, hU, W, hW, h⟩
  obtain ⟨t, ht⟩ := (h 1 one_pos).exists
  simpa using (ht true (mem_of_mem_nhds hU) false (mem_of_mem_nhds hW)).2

-- An extinct numerator is allowed.
example : DensityBetter (fun _ b ↦ if b then 1 else 0) true false := by
  refine ⟨{true}, mem_nhds_discrete.mpr rfl, {false}, mem_nhds_discrete.mpr rfl,
    fun ε hε ↦ Eventually.of_forall fun _ ↦ ?_⟩
  rintro x rfl y rfl
  simp [hε]

example : IsClonalTrajectory (Measure.dirac true) (fun _ (_ : Fin 1) ↦ 0)
    (fun _ _ _ _ ↦ 0) (fun _ _ ↦ 1) where
  measurable _ _ := measurable_const
  nonneg _ _ _ := zero_le_one
  bounded := ⟨1, by simp⟩
  evolution _ _ _ := (hasDerivAt_const _ _).hasDerivWithinAt
  clonal _ _ _ h := (one_ne_zero h).elim

example : HasUniformGrowthRates (fun _ (_ : Bool) ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨fun _ _ _ ↦ one_pos, by simp, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  exact fun ε hε ↦ Eventually.of_forall fun _ _ ↦ by simpa using hε

-- A mixed term occurs once; lower triangular entries are ignored.
example (c : ℝ) : quadraticFitness (fun _ ↦ 0)
    (fun i j : Fin 2 ↦ if i < j then 1 else if i = j then 0 else c)
    (fun i ↦ if i = 0 then 2 else 3) = 6 := by
  have h : Finset.Ici (1 : Fin 2) = {1} := by decide
  have h' : Finset.Ici (0 : Fin 2) = Finset.univ := by decide
  norm_num [quadraticFitness, Fin.sum_univ_two, h, h']

-- A normalised linear term and a nonzero square fit three distinct scores.
example : FitsRanking (fun _ ↦ 1) (fun _ _ ↦ 1)
    (fun i : Fin 3 ↦ fun _ : Fin 1 ↦ 2 - (i.val : ℝ)) := by
  rw [← strictAnti_quadraticFitness_iff, Fin.strictAnti_iff_succ_lt]
  intro i
  have h : Finset.Ici (0 : Fin 1) = Finset.univ := by decide
  fin_cases i <;> norm_num [quadraticFitness, h]

-- No coefficients separate a repeated observation.
example (B : Fin 2 → ℝ) (C : Fin 2 → Fin 2 → ℝ) (m : Fin 2 → ℝ) :
    ¬FitsRanking B C (fun _ : Fin 2 ↦ m) := by
  simp [FitsRanking]

example (B : Fin 2 → ℝ) (C : Fin 2 → Fin 2 → ℝ) (m : Fin 2 → ℝ) :
    FitsRanking B C (fun _ : Fin 1 ↦ m) := fun k ↦ Fin.elim0 k

end DomainsTest.Biology.Ecology.ClonalFitness
