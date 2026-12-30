/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SocialSelection.WorkerSterilityRandomMating

/-! # Checks for the colony dynamics of a worker-sterility allele from random mating -/

open MeasureTheory Domains.Biology.PopulationGenetics.WorkerSterility
open MathlibExt.Probability.PoissonWeakConvergence (binomialProbMeasure)

/-- An empty population has no drones and no births, and stays empty. -/
example (D : Dominance) (n : ℕ) [NeZero n] (t : ℝ) :
    IsRandomMatingColonyDynamicsAt D (fun _ => 1) (fun _ => 1) n 1 1 1 (fun _ _ => 0) t := by
  refine isRandomMatingColonyDynamicsAt_iff.2 ⟨by norm_num, by norm_num, by norm_num, rfl, rfl,
    fun z _ => by norm_num, fun i => le_rfl, ?_⟩
  convert hasDerivAt_const t (fun _ : Colony n => (0 : ℝ)) using 1
  funext i
  simp [colonyField, gyneNumber]

/-- With one mating and only `aa,1` colonies, all workers are sterile, the queens supply all drones
and the state is stationary. -/
example (t : ℝ) : IsRandomMatingColonyDynamicsAt .recessive (fun _ => 1) id 1 1 (1 / 2) (1 / 3)
    (fun _ i => if i = (.aa, 1) then 1 else 0) t := by
  refine isRandomMatingColonyDynamicsAt_iff.2 ⟨by norm_num, by norm_num, by norm_num, rfl, rfl,
    fun z hz => ⟨zero_le_one, hz⟩, fun i => by by_cases hi : i = (.aa, 1) <;> simp [hi], ?_⟩
  convert hasDerivAt_const t (fun i : Colony 1 => if i = (.aa, 1) then (1 : ℝ) else 0) using 1
  funext ⟨G, m⟩
  have hd := daughterFraction_mutantQueen (n := 1) 1
  have hz := (sterileFraction_recessive (n := 1) 1).2.2
  norm_num at hd hz
  simp only [colonyField, deathRate, Pi.smul_apply, smul_eq_mul, gyneNumber, droneNumber,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hd.1, hd.2.1, hd.2.2,
    droneFraction, hz, id_eq, sub_self, zero_mul, Genotype.alleles,
    MathlibExt.Biology.PopulationGenetics.HardyWeinberg.transmit_apply]
  fin_cases m <;> cases G <;> norm_num [hd]

/-- A model whose queens supply no sons even at full sterility is not admissible. -/
example (D : Dominance) (X : ℝ → Colony 1 → ℝ) (t : ℝ) :
    ¬ IsRandomMatingColonyDynamicsAt D (fun _ => 1) (fun _ => 0) 1 1 1 1 X t := by
  simp [isRandomMatingColonyDynamicsAt_iff, IsColonyDynamicsAt]

/-- With two matings and equal numbers of `A` and `a` drones, half the colonies are founded with
one mate of each type. -/
example : (binomialProbMeasure 2 (Set.projIcc 0 1 zero_le_one (1 / (1 + 1))) : Measure ℝ).real
    {((1 : ℕ) : ℝ)} = 1 / 2 := by
  refine (ProbabilityTheory.map_cast_binomial_real_singleton 2 1 _).trans ?_
  rw [Set.projIcc_of_mem _ (by norm_num)]
  norm_num
