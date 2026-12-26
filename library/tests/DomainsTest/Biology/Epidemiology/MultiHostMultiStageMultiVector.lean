/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MultiHostMultiStageMultiVector
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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

For the limiting system, with one host, one vector and two infectious stages:
`DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.testState_vectorField`
evaluates all six equations at a state with distinct compartments, whose susceptible hosts are
not at their limiting population;
`DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.testParams_diseaseFree` and
`DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.infectionFree_equilibrium`
check the disease-free equilibrium and its uniqueness among infection-free states;
`DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.boundaryState_mem`,
`DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.overCapacityState_not_mem` and
`DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.negativeState_not_mem` check the
inequalities of `Ω`; and
`DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.freeTrajectory_attracted` and
`DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.freeTrajectory_invariant`
apply attraction and positive invariance to explicit infection-free solutions.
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
  norm_num [eNorm_eq_nnNorm, nnNorm_div, ENNReal.coe_div]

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

/-! ### The limiting system -/

-- One host, one vector and two infectious stages, with `N = 4 / 2 = 2` and
-- `N_v = 3 / (1 + 2) = 1`.
def testParams : Params (Fin 1) (Fin 1) 2 where
  Λh := fun _ => 4
  μ := fun _ => 2
  ν := fun _ => 3
  η := fun l _ => if l = 0 then 1 else 2
  γ := fun l _ => if l = 0 then 5 else 0
  Λv := fun _ => 3
  μv := fun _ => 1
  δv := fun _ => 2
  A := fun _ _ => 1
  Bdiamond := fun _ _ => 2
  B := fun l _ _ => if l = 0 then 1 else 2

private theorem testParams_admissible : testParams.IsAdmissible := by
  constructor
  all_goals intros
  all_goals norm_num [testParams]
  all_goals first
    | (split_ifs <;> norm_num)
    | (intro h; subst h; norm_num at *)

-- `S = 6`, `S_v = 5`, `E = 9`, `I₀ = 3`, `I₁ = 4` and `I_v = 7`, with `S / N = 3`.
def testState : Compartment (Fin 1) (Fin 1) 2 → ℝ
  | .inl (.inl _) => 6
  | .inl (.inr _) => 5
  | .inr (.inl (.inl _)) => 9
  | .inr (.inl (.inr (l, _))) => if l = 0 then 3 else 4
  | .inr (.inr _) => 7

/-- `DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.testState_vectorField`
evaluates the limiting system at a state with distinct compartments, whose susceptible hosts
`S = 6` are three times their limiting population `N = 2`. The host incidence is `42`, the vector
incidence is `55 / 2`, and the stage inflows are `ν E = 27` and `γ₀ I₀ = 15`. -/
theorem testState_vectorField :
    vectorField testParams testState (.inl (.inl 0)) = -50 ∧
      vectorField testParams testState (.inr (.inl (.inl 0))) = -3 ∧
      vectorField testParams testState (.inr (.inl (.inr (0, 0)))) = 3 ∧
      vectorField testParams testState (.inr (.inl (.inr (1, 0)))) = -1 ∧
      vectorField testParams testState (.inl (.inr 0)) = -79 / 2 ∧
      vectorField testParams testState (.inr (.inr 0)) = 13 / 2 := by
  norm_num [vectorField, hostIncidence, vectorIncidence, stageInflow, stageExit, testParams,
    testState, hostPopulation, Matrix.hadamard, Fin.sum_univ_succ]

/-- `DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.testParams_diseaseFree`
checks that the disease-free equilibrium has `S = N = 4 / 2` and `S_v = N_v = 3 / (1 + 2)`, and
that it is an equilibrium. -/
theorem testParams_diseaseFree :
    diseaseFreeEquilibrium testParams (.inl (.inl 0)) = 2 ∧
      diseaseFreeEquilibrium testParams (.inl (.inr 0)) = 1 ∧
      vectorField testParams (diseaseFreeEquilibrium testParams) = 0 :=
  ⟨by norm_num [diseaseFreeEquilibrium, hostPopulation, testParams],
    by norm_num [diseaseFreeEquilibrium, vectorPopulation, testParams],
    vectorField_diseaseFreeEquilibrium testParams_admissible⟩

/-- `DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.infectionFree_equilibrium`
derives `S = 2` and `S_v = 1` at every infection-free equilibrium, while the infection-free state
with `S = 1` and `S_v = 1` is not an equilibrium. -/
theorem infectionFree_equilibrium :
    (∀ x : Compartment (Fin 1) (Fin 1) 2 → ℝ, (∀ c, x (.inr c) = 0) →
      vectorField testParams x = 0 → x (.inl (.inl 0)) = 2 ∧ x (.inl (.inr 0)) = 1) ∧
      vectorField testParams (fun c => match c with
        | .inl (.inl _) => 1
        | .inl (.inr _) => 1
        | .inr _ => 0) (.inl (.inl 0)) = 2 := by
  refine ⟨fun x hinf hx => ?_, ?_⟩
  · rw [eq_diseaseFreeEquilibrium_of_vectorField_eq_zero testParams_admissible hinf hx]
    exact ⟨testParams_diseaseFree.1, testParams_diseaseFree.2.1⟩
  · norm_num [vectorField, hostIncidence, testParams, hostPopulation]

-- Host total `1 + 1/2 + 1/4 + 1/4 = 2` and vector total `1/2 + 1/2 = 1`.
noncomputable def boundaryState : Compartment (Fin 1) (Fin 1) 2 → ℝ
  | .inl (.inl _) => 1
  | .inl (.inr _) => 1 / 2
  | .inr (.inl (.inl _)) => 1 / 2
  | .inr (.inl (.inr _)) => 1 / 4
  | .inr (.inr _) => 1 / 2

/-- `DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.boundaryState_mem` checks a
state of `Ω` whose host and vector totals equal the limiting populations `2` and `1`. -/
theorem boundaryState_mem : boundaryState ∈ feasibleRegion testParams := by
  refine ⟨fun c => ?_, fun i => ?_, fun j => ?_⟩
  · rcases c with (i | j) | ((i | ⟨l, i⟩) | j) <;> norm_num [boundaryState]
  · norm_num [hostTotal, boundaryState, hostPopulation, testParams, Fin.sum_univ_succ]
  · norm_num [vectorTotal, boundaryState, vectorPopulation, testParams]

/-- `DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.overCapacityState_not_mem`
checks that a state whose host total `9 / 4` exceeds the limiting population `2` only through its
second infectious stage lies outside `Ω`. -/
theorem overCapacityState_not_mem :
    Function.update boundaryState (.inr (.inl (.inr (1, 0)))) (1 / 2) ∉
      feasibleRegion testParams := by
  rintro ⟨-, h, -⟩
  have := h 0
  norm_num [hostTotal, boundaryState, hostPopulation, testParams, Fin.sum_univ_succ,
    Function.update_apply] at this

/-- `DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.negativeState_not_mem`
checks that a state with a negative latent compartment and admissible totals lies outside `Ω`. -/
theorem negativeState_not_mem :
    Function.update boundaryState (.inr (.inl (.inl 0))) (-1 / 2) ∉
      feasibleRegion testParams := by
  rintro ⟨h, -, -⟩
  have := h (.inr (.inl (.inl 0)))
  norm_num at this

-- The infection-free trajectory `S(t) = 2 + a e^{-2t}`, `S_v(t) = 1 + b e^{-3t}`.
noncomputable def freeTrajectory (a b t : ℝ) : Compartment (Fin 1) (Fin 1) 2 → ℝ
  | .inl (.inl _) => 2 + a * Real.exp (-2 * t)
  | .inl (.inr _) => 1 + b * Real.exp (-3 * t)
  | .inr _ => 0

private theorem freeTrajectory_isSolution (a b : ℝ) :
    IsSolution testParams (freeTrajectory a b) := by
  intro t _
  refine HasDerivAt.hasDerivWithinAt (hasDerivAt_pi.2 fun c => ?_)
  rcases c with (i | j) | c
  · have h : HasDerivAt (fun s => 2 + a * Real.exp (-2 * s))
        (a * (Real.exp (-2 * t) * (-2 * 1))) t :=
      ((((hasDerivAt_id t).const_mul (-2)).exp).const_mul a).const_add 2
    have hv : vectorField testParams (freeTrajectory a b t) (.inl (.inl i)) =
        a * (Real.exp (-2 * t) * (-2 * 1)) := by
      simp only [vectorField, hostIncidence, freeTrajectory]
      norm_num [testParams, hostPopulation]
      ring
    rw [hv]
    exact h
  · have h : HasDerivAt (fun s => 1 + b * Real.exp (-3 * s))
        (b * (Real.exp (-3 * t) * (-3 * 1))) t :=
      ((((hasDerivAt_id t).const_mul (-3)).exp).const_mul b).const_add 1
    have hv : vectorField testParams (freeTrajectory a b t) (.inl (.inr j)) =
        b * (Real.exp (-3 * t) * (-3 * 1)) := by
      simp only [vectorField, vectorIncidence, freeTrajectory]
      norm_num [testParams]
      ring
    rw [hv]
    exact h
  · have h0 : vectorField testParams (freeTrajectory a b t) (.inr c) = 0 := by
      rcases c with (i | ⟨l, i⟩) | j
      · simp [vectorField, hostIncidence, freeTrajectory]
      · simp only [vectorField, stageInflow, freeTrajectory]
        split_ifs <;> simp
      · simp [vectorField, vectorIncidence, freeTrajectory]
    rw [h0]
    exact hasDerivAt_const t 0

/-- `DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.freeTrajectory_attracted`
applies attraction to the infection-free solution `S(t) = 2 + 2 e^{-2t}`, `S_v(t) = 1`, which
starts outside `Ω` with host total `4`. -/
theorem freeTrajectory_attracted :
    freeTrajectory 2 0 0 ∉ feasibleRegion testParams ∧
      Filter.Tendsto (fun t => Metric.infDist (freeTrajectory 2 0 t) (feasibleRegion testParams))
        Filter.atTop (nhds 0) := by
  refine ⟨?_, (freeTrajectory_isSolution 2 0).tendsto_infDist_feasibleRegion testParams_admissible
    fun c => ?_⟩
  · rintro ⟨-, h, -⟩
    have := h 0
    norm_num [hostTotal, freeTrajectory, hostPopulation, testParams, Fin.sum_univ_succ] at this
  · rcases c with (i | j) | c <;> norm_num [freeTrajectory]

/-- `DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector.freeTrajectory_invariant`
applies positive invariance to the infection-free solution `S(t) = 2 - e^{-2t}`,
`S_v(t) = 1 - e^{-3t} / 2`, which starts in `Ω`. -/
theorem freeTrajectory_invariant {t : ℝ} (ht : 0 ≤ t) :
    freeTrajectory (-1) (-1 / 2) t ∈ feasibleRegion testParams := by
  refine (freeTrajectory_isSolution _ _).mem_feasibleRegion testParams_admissible ?_ ht
  refine ⟨fun c => ?_, fun i => ?_, fun j => ?_⟩
  · rcases c with (i | j) | c <;> norm_num [freeTrajectory]
  · norm_num [hostTotal, freeTrajectory, hostPopulation, testParams, Fin.sum_univ_succ]
  · norm_num [vectorTotal, freeTrajectory, vectorPopulation, testParams]

end DomainsTest.Biology.Epidemiology.MultiHostMultiStageMultiVector
