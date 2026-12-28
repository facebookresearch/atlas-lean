/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.SerialTransferKingman

/-! # Tests for the neutral serial-transfer genealogy -/

open Filter Topology MeasureTheory ProbabilityTheory
open WantedExt.Biology.SerialTransferKingmanWanted
open MathlibExt.Biology.PopulationGenetics.Coalescent.Cannings
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.CanningsKingman

-- Doubling at unit rate gives geometric mass one quarter at family size two.
example : yuleFamilyMass 1 2 2 = 1 / 4 := by
  norm_num [yuleFamilyMass, serialTransferStop, Real.exp_neg, Real.exp_log]

-- From two families of size two there is one way to choose both members of the first.
example : sampleCountMass ![2, 2] ![2, 0] = 1 / 6 := by
  norm_num [sampleCountMass, Fin.sum_univ_two, Fin.prod_univ_two, Nat.choose]

-- The mass is zero both off the count simplex and when there are too few individuals.
example : sampleCountMass ![2, 2] ![1, 0] = 0 ∧ sampleCountMass ![0, 1] ![1, 1] = 0 := by
  norm_num [sampleCountMass, Fin.sum_univ_two, Fin.prod_univ_two, Nat.choose]

-- At expansion factor two the coalescent clock is one: this is convergence of the actual paths.
example (W : (N : ℕ) → CanningsModel N)
    (h : ∀ N ν, offspringLawMass (W N) ν =
      ∑' K : Fin N → ℕ, (∏ i, yuleFamilyMass 1 2 (K i)) * sampleCountMass K ν) :
    TendstoInDistribution (fun N => rescaledAncestralPath (N := N) (n := 2) 1 1)
      atTop (kingmanPath 2 1) (fun N => IteratedRandomMap.pathMeasure (W N).law.toMeasure)
      (ctmcInputMeasure (isRateMatrix_partitionRate (n := 2))) := by
  have hz : serialTransferScale 2 = 1 := by norm_num [serialTransferScale]
  simpa only [hz] using (tendsto_serialTransfer_kingman 1 2 (by norm_num) (by norm_num) W h
    2 1 one_pos (fun _ : Fin 1 => 0) le_rfl monotone_const (fun _ => ⊥)).1
