/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MultiHostMultiStageMultiVector
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete multi-host, multi-stage, multi-vector reproduction numbers

`DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.oneStage_R0_sq` checks positive
transmission and incubation with one host, one vector, and one infectious stage.
`DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.twoStage_R0_sq` also checks nonzero
progression into a second infectious stage.
`DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.multiSpecies_R0_sq` checks distinct
transmission rates with two hosts and two vectors and a nonsymmetric rank-one cycle matrix.
All three derive concrete values from
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.R0_sq_eq_spectralRadius`.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector

open Matrix WantedExt.Biology.MultiHostMultiStageMultiVectorWanted
open scoped BigOperators

private def oneStage : Params (Fin 1) (Fin 1) 1 where
  Λh := fun _ => 1
  μ := fun _ => 1
  ν := fun _ => 1
  η := fun _ _ => 1
  γ := fun _ _ => 0
  Λv := fun _ => 1
  μv := fun _ => 1
  δv := fun _ => 0
  A := fun _ _ => 1
  Bdiamond := fun _ _ => 1
  B := fun _ _ _ => 1

private theorem oneStage_admissible : oneStage.IsAdmissible := by
  constructor <;> intros <;> norm_num [oneStage]

private def twoStage : Params (Fin 1) (Fin 1) 2 where
  Λh := fun _ => 1
  μ := fun _ => 1
  ν := fun _ => 1
  η := fun _ _ => 0
  γ := fun l _ => if l = 0 then 1 else 0
  Λv := fun _ => 1
  μv := fun _ => 1
  δv := fun _ => 0
  A := fun _ _ => 1
  Bdiamond := fun _ _ => 1
  B := fun _ _ _ => 1

private theorem twoStage_admissible : twoStage.IsAdmissible := by
  constructor
  all_goals intros
  all_goals norm_num [twoStage]
  · rename_i l i
    fin_cases l <;> norm_num [twoStage]
  · rename_i l i hl
    fin_cases l <;> norm_num [twoStage] at *

private theorem oneStage_cycle :
    (vectorCycleMatrix oneStage).map (algebraMap ℝ ℂ) =
      (1 / 4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [vectorCycleMatrix, oneStage, vectorPopulation, hostPopulation, stageWeight,
    stageExit, Matrix.mul_apply, Matrix.diagonal, Matrix.hadamard, Fin.sum_univ_succ,
    Finset.prod_filter,
    Fin.prod_univ_two]

private theorem twoStage_cycle :
    (vectorCycleMatrix twoStage).map (algebraMap ℝ ℂ) =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [vectorCycleMatrix, twoStage, vectorPopulation, hostPopulation, stageWeight,
    stageExit, Matrix.mul_apply, Matrix.diagonal, Matrix.hadamard, Fin.sum_univ_succ,
    Finset.prod_filter,
    Fin.prod_univ_two]

private def multiSpecies : Params (Fin 2) (Fin 2) 1 where
  Λh := fun _ => 1
  μ := fun _ => 1
  ν := fun _ => 1
  η := fun _ _ => 1
  γ := fun _ _ => 0
  Λv := fun _ => 1
  μv := fun _ => 1
  δv := fun _ => 0
  A := fun _ _ => 1
  Bdiamond := !![1, 2; 2, 4]
  B := fun _ => !![1, 2; 3, 4]

private theorem multiSpecies_admissible : multiSpecies.IsAdmissible := by
  constructor
  all_goals intros
  all_goals norm_num [multiSpecies]
  · rename_i i j
    fin_cases i <;> fin_cases j <;> norm_num
  · rename_i l i j
    fin_cases i <;> fin_cases j <;> norm_num

private theorem multiSpecies_cycle :
    (vectorCycleMatrix multiSpecies).map (algebraMap ℝ ℂ) =
      (!![7 / 4, 7 / 2; 5 / 2, 5] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [vectorCycleMatrix, multiSpecies, vectorPopulation, hostPopulation, stageWeight,
      stageExit, Matrix.mul_apply, Matrix.diagonal, Matrix.hadamard, Matrix.transpose_apply,
      Function.swap, Fin.sum_univ_succ, Finset.prod_filter]

private theorem multiSpecies_radius :
    spectralRadius ℂ (!![7 / 4, 7 / 2; 5 / 2, 5] : Matrix (Fin 2) (Fin 2) ℂ) =
      (27 / 4 : ENNReal) := by
  have hc : (!![7 / 4, 7 / 2; 5 / 2, 5] : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (27 / 4)) := by
    rw [Matrix.charpoly_fin_two]
    norm_num
    ring
  have hs (z : ℂ) :
      z ∈ spectrum ℂ (!![7 / 4, 7 / 2; 5 / 2, 5] : Matrix (Fin 2) (Fin 2) ℂ) ↔
        z = 0 ∨ z = 27 / 4 := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc]
    simp [Polynomial.IsRoot, sub_eq_zero]
  simp only [spectralRadius_eq_of_unital, hs, iSup_or, iSup_sup_eq]
  norm_num

/-- `DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.oneStage_R0_sq` gives the
squared reproduction number with positive transmission, incubation, and recovery. -/
theorem oneStage_R0_sq :
    ∃ p : Params (Fin 1) (Fin 1) 1, p.IsAdmissible ∧
      (MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
        (newInfectionMatrix p) (transitionMatrix p)) ^ 2 = 1 / 4 := by
  refine ⟨oneStage, oneStage_admissible, ?_⟩
  rw [R0_sq_eq_spectralRadius (by decide) oneStage oneStage_admissible, oneStage_cycle]
  simp [spectralRadius_eq_of_unital, ← Algebra.algebraMap_eq_smul_one,
    spectrum.scalar_eq]

/-- `DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.twoStage_R0_sq` gives the
squared reproduction number with positive transmission, incubation, and progression. -/
theorem twoStage_R0_sq :
    ∃ p : Params (Fin 1) (Fin 1) 2, p.IsAdmissible ∧
      (MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
        (newInfectionMatrix p) (transitionMatrix p)) ^ 2 = 1 / 2 := by
  refine ⟨twoStage, twoStage_admissible, ?_⟩
  rw [R0_sq_eq_spectralRadius (by decide) twoStage twoStage_admissible, twoStage_cycle]
  simp [spectralRadius_eq_of_unital, ← Algebra.algebraMap_eq_smul_one,
    spectrum.scalar_eq]

/-- `DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.multiSpecies_R0_sq` gives the
squared reproduction number for distinct transmission rates with two hosts and two vectors. -/
theorem multiSpecies_R0_sq :
    ∃ p : Params (Fin 2) (Fin 2) 1, p.IsAdmissible ∧
      (MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
        (newInfectionMatrix p) (transitionMatrix p)) ^ 2 = 27 / 4 := by
  refine ⟨multiSpecies, multiSpecies_admissible, ?_⟩
  rw [R0_sq_eq_spectralRadius (by decide) multiSpecies multiSpecies_admissible,
    multiSpecies_cycle, multiSpecies_radius]
  norm_num

end DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector
