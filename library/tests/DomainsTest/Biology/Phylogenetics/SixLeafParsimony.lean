/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.SixLeafParsimony
import Mathlib.Tactic.NormNum

/-!
# Tests for the six-leaf parsimony gap

These examples check both signs on individual patterns, the repeated part in the
three-three partition, and the one-allele boundary.
-/

open Biology.Phylogenetics.SixLeafParsimony
open MathlibExt.Biology.PopulationGenetics.Ewens
open Cslib.Bioinformatics.Phylogenetics.Parsimony

example : IsUnitCost (caterpillar (S := Bool)) ∧ IsUnitCost (symmetric (S := Bool)) := by
  simp [caterpillar, symmetric, IsUnitCost]

example : scoreGap (fun i => decide (i = 2 ∨ i = 3)) = 1 := by decide

example : scoreGap (fun i => decide (i.val < 3)) = -1 := by decide

example : scoreGap (fun i => i) = 0 := by decide

example : conditionalGap (Nat.Partition.indiscrete 6) = 0 := by
  rw [conditionalGap, ite_eq_left (by decide), splitMean_values.1]

example : conditionalGap threeThree = -1 / 10 := by
  simpa [conditionalGap, threeThree] using splitMean_values.2.2.2

example : ewensProb 1 twoFour = 1 / 8 ∧ ewensProb 1 threeThree = 1 / 18 := by
  rw [(informative_probabilities one_pos).1, (informative_probabilities one_pos).2]
  norm_num

example : expectedGap 0 = 0 := by
  simp [expectedGap, ewensProb, ascPochhammer_succ_eval]
