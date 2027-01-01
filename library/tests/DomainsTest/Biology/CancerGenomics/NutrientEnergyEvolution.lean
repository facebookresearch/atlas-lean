/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.NutrientEnergyEvolution
import DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardNutrient

/-!
# Tests of the nutrient evolution theorem

Use the unit-ball model with a nonconstant initial phase for existence and the endpoint
energy identity. For the other two conclusions compare with the known equilibrium.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient
open DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardNutrient
open WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardNutrientWanted

namespace DomainsTest.Biology.CancerGenomics.NutrientEnergyEvolution

example : ∃ φ σ dφ dσ dμ,
    witness.IsWeakSolution 1 (fun x => ‖x‖) (fun _ => 0) φ σ dφ dσ dμ ∧
    IsContinuousL2On witness.Ω 1 φ ∧ IsContinuousL2On witness.Ω 1 σ ∧
    witness.freeEnergy (φ 1) (σ 1) +
      (∫ w in Ioo 0 1 ×ˢ witness.Ω, witness.dissipation φ σ dφ dσ dμ w) =
      witness.freeEnergy (fun x => ‖x‖) (fun _ => 0) := by
  have : IsFiniteMeasure (volume.restrict witness.Ω) :=
    isFiniteMeasure_restrict.2 witness_measure_ne_top
  have hf : MemLp (fun x : E 3 => ‖x‖) 2 (volume.restrict witness.Ω) := by
    refine MemLp.of_bound continuous_norm.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem (s := witness.Ω) measurableSet_ball] with a ha
    simpa only [norm_norm, dist_zero_right] using
      (show dist a 0 ≤ 1 from (Metric.mem_ball.1 ha).le)
  have hi : witness.IsAdmissibleInitialData (fun x => ‖x‖) (fun _ => 0) :=
    ⟨hf, hf.integrable_sq, memLp_const 0⟩
  obtain ⟨φ, σ, dφ, dσ, dμ, hw, -, -, he⟩ := (weakSolutions_wellPosed witness 1 one_pos
    witness_domain one_pos one_pos le_rfl).1 1 witness_existenceHypotheses _ _ hi
  obtain ⟨-, -, hc, hd, h⟩ := he (by norm_num)
  exact ⟨φ, σ, dφ, dσ, dμ, hw, hc, hd, h 1 ⟨one_pos, le_rfl⟩⟩

example {φ σ dφ dσ dμ}
    (h : witness.IsWeakSolution 1 (fun _ => 1) (fun _ => 2) φ σ dφ dσ dμ) :
    φ 1 =ᵐ[volume.restrict witness.Ω] (fun _ => 1) ∧
      σ 1 =ᵐ[volume.restrict witness.Ω] (fun _ => 2) := by
  exact (weakSolutions_wellPosed witness 1 one_pos witness_domain one_pos one_pos le_rfl).2.2
    0 witness_continuousDependenceHypotheses _ _ _ _ _ _ _ _ _ _ _ _ witness_initialData
      h (witness_isWeakSolution 1) 1 ⟨zero_le_one, le_rfl⟩

example {φ σ dφ dσ dμ}
    (h : witness.IsWeakSolution 1 (fun _ => 1) (fun _ => 2) φ σ dφ dσ dμ)
    (hb : witness.NormsLE 1 (4 * volume.real witness.Ω) φ σ dφ dσ dμ) :
    (∫ t in Ioo (0 : ℝ) 1, h1DualNorm witness.Ω
      (witness.chemicalPotential (φ t) (σ t) -
        witness.chemicalPotential (fun _ => 1) (fun _ => 2)) ^ 2) = 0 := by
  obtain ⟨_, -, hc⟩ := (weakSolutions_wellPosed witness 1 one_pos witness_domain
    one_pos one_pos le_rfl).2.1 0 witness_continuousDependenceHypotheses
      (4 * volume.real witness.Ω)
  have he := (hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ witness_initialData witness_initialData h
    (witness_isWeakSolution 1) hb witness_normsLE 1 ⟨one_pos, le_rfl⟩).2 (by norm_num)
  have hz (a : ℝ) : h1DualNorm witness.Ω ((fun _ => a) - (fun _ => a)) = 0 := by
    rw [sub_self]; exact witness_h1DualNorm_zero
  simp only [hz, zero_pow (by decide : 2 ≠ 0), zero_add, mul_zero] at he
  exact le_antisymm he (integral_nonneg fun _ => sq_nonneg _)

end DomainsTest.Biology.CancerGenomics.NutrientEnergyEvolution
