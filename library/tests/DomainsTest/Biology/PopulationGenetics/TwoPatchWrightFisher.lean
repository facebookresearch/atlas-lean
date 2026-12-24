/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.TwoPatchWrightFisher

/-!
# Tests for neutral two-patch migration and the merged profile
-/

open Domains.Biology.PopulationGenetics.TwoPatchWrightFisher

namespace DomainsTest.Biology.PopulationGenetics.TwoPatchWrightFisher

private noncomputable def small : Chain where
  N := 2
  M := 1
  d := ⟨1 / 2, by constructor <;> norm_num⟩
  κ := 1
  size := by norm_num
  pos := by decide
  rate := by constructor <;> norm_num

-- Opposite initial frequencies give success probabilities 1/4 and 1/2.
example : small.transition 0 1 (1, 0) = 3 / 16 := by
  norm_num [small, Chain.transition, migrate, bernstein_apply, Nat.choose]

example : small.transition 1 1 (Fin.last 2, Fin.last 1) = 1 := small.absorbing.2

example : ∑ ij, small.transition 0 1 ij * pooled small.d (bernstein.z ij.1)
    (bernstein.z ij.2) = 1 / 3 := by
  rw [small.mean_pooled]
  norm_num [small, pooled]

-- An edge away from extinction, and the diagonal equality case.
example (κ : ℝ) : -generator (1 / 2) κ (merged (1 / 2)) 0 (1 / 2) = 3 / 5 := by
  rw [neg_generator_merged (by norm_num) κ (by norm_num [pooled, Set.mem_Ioo])]
  norm_num [pooled]

example (κ : ℝ) : -generator 1 κ (merged 1) (1 / 2) (1 / 2) = 1 := by
  rw [neg_generator_merged (by norm_num) κ (by norm_num [pooled, Set.mem_Ioo])]
  norm_num [pooled]

end DomainsTest.Biology.PopulationGenetics.TwoPatchWrightFisher
