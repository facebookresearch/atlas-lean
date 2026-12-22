/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.DriveResistanceHitchhiking

namespace DomainsTest.Biology.PopulationGenetics.DriveResistance

open Domains.Biology.PopulationGenetics.DriveResistance
open WantedExt.Biology.DriveResistanceTransmissionWanted
open MathlibExt.Biology.PopulationGenetics Linkage Selection

-- Starting in linkage equilibrium, distortion creates negative disequilibrium.
-- Charging the same cost for resistance as for drive reverses the gain.
example :
    let x : Bool × Bool → ℝ := fun _ => 1 / 4
    let y := transmittedGametes (1 / 2) dominantDistortion (fun z => x z.1 * x z.2)
    linkageDiseq y = -(1 / 32) ∧ alleleFreqSnd y true = 1 / 2 ∧
    alleleFreqSnd (select y (gameteFitness (1 / 2) 0)) true = 12 / 23 ∧
    alleleFreqSnd (select y (gameteFitness (1 / 2) (1 / 2))) true = 6 / 17 := by
  intro x y
  have hy : y = fun g => if g.2 then (1 : ℝ) / 4 else if g.1 then 5 / 16 else 3 / 16 := by
    funext ⟨a, b⟩
    cases a <;> cases b <;>
      norm_num [y, x, transmittedGametes, gameteOutput, firstHomologueProbability, copies,
        dominantDistortion, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [hy]
  norm_num [linkageDiseq, alleleFreqSnd, select, gameteFitness, meanFitness, sum_four,
    Fintype.sum_bool]

-- With only `Ar` and `aR` at equal frequencies, removing `AA` eliminates a quarter
-- of the zygotes and none of the resistance copies.
example :
    let x : Bool × Bool → ℝ := fun g => if g.1 = g.2 then 0 else 1 / 2
    let Z : Diploid → ℝ := fun z => x z.1 * x z.2
    let survivors := select Z lethalViability
    meanFitness Z lethalViability = 3 / 4 ∧
    alleleFreqSnd (transmittedGametes (1 / 2) dominantDistortion survivors) true = 2 / 3 := by
  intro x Z survivors
  obtain ⟨hm, _, hs⟩ := lethalHitchhiking (x := x)
    (by intro g; unfold x; split <;> norm_num) (by norm_num [sum_four, x])
  have hw : meanFitness Z lethalViability = 3 / 4 := by
    rw [hm]
    norm_num [alleleFreqFst, Fintype.sum_bool, x]
  obtain ⟨hq, ht, _⟩ := hs (by rw [hw]; norm_num)
  refine ⟨hw, ?_⟩
  rw [ht, hq, hw]
  norm_num [alleleFreqFst, alleleFreqSnd, linkageDiseq, Fintype.sum_bool, x]

-- Fixation of the lethal allele leaves no survivors.
example :
    let x : Bool × Bool → ℝ := fun g => if g.1 then 1 / 2 else 0
    meanFitness (fun z : Diploid => x z.1 * x z.2) lethalViability = 0 := by
  norm_num [meanFitness, lethalViability, Fintype.sum_prod_type, Fintype.sum_bool]

end DomainsTest.Biology.PopulationGenetics.DriveResistance
