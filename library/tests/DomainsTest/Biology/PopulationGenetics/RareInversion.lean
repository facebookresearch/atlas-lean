/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.RareInversion
import Mathlib.Tactic.NormNum

/-! # Tests for a recombination-suppressing inversion -/

open MathlibExt.Biology.PopulationGenetics.Linkage
open MathlibExt.Biology.PopulationGenetics.Selection
open Domains.Biology.PopulationGenetics.RareInversion

-- At free recombination, migration and selection take (5,3,3,5)/16 to (3,1,1,3)/8.
-- Recombination returns the residents to the original distribution but spares the inversion.
example :
    let x : Bool × Bool → ℝ := fun g => if g.1 = g.2 then 5 / 16 else 3 / 16
    let w := islandViability (4 / 5) (4 / 5)
    let y := select (islandMigration (7 / 17) x) w
    recombine (1 / 2) y = x ∧ x (true, true) < y (true, true) ∧
      inversionMultiplier (7 / 17) x w 0 = 6 / 5 := by
  intro x w y
  have hy : y = fun g => if g.1 = g.2 then 3 / 8 else 1 / 8 := by
    funext ⟨a, b⟩
    cases a <;> cases b <;>
      norm_num [y, select, meanFitness, sum_four, islandMigration, w, islandViability, x]
  rw [hy]
  refine ⟨?_, by norm_num [x], ?_⟩
  · funext ⟨a, b⟩
    cases a <;> cases b <;> norm_num [recombine, alleleFreqFst, alleleFreqSnd, x]
  · norm_num [inversionMultiplier, meanFitness, sum_four, islandMigration, w, islandViability, x]

-- With no migration or recombination, a resident population fixed for AB is neutral
-- with respect to the inversion, even with unequal selective advantages.
example :
    let x : Bool × Bool → ℝ := fun g => if g = (true, true) then 1 else 0
    let w := islandViability 1 2
    recombine 0 (select (islandMigration 0 x) w) = x ∧ inversionMultiplier 0 x w 0 = 1 := by
  intro x w
  constructor
  · funext ⟨a, b⟩
    cases a <;> cases b <;>
      norm_num [recombine, select, meanFitness, sum_four, islandMigration, w, islandViability, x]
  · norm_num [inversionMultiplier, meanFitness, sum_four, islandMigration, w, islandViability, x]

-- With half the population inverted and half ab, the inversion contributes to the mean:
-- fitnesses 6 and 1 give a multiplier of 12/7, not 12.
example :
    let x : Bool × Bool → ℝ := fun g => if g = (false, false) then 1 / 2 else 0
    inversionMultiplier 0 x (islandViability 1 2) (1 / 2) = 12 / 7 := by
  intro x
  norm_num [inversionMultiplier, meanFitness, sum_four, islandMigration, islandViability, x]
