/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DoubleStarAbsorption
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The double star with one leaf on each side -/

namespace DomainsTest.Biology.Ecology.DoubleStarAbsorption

open Finset WantedExt.Biology.Ecology.DoubleStarAbsorptionWanted
open DoubleStar
open Domains.Biology.Ecology.DeathBirthMoran (fitness replace)

-- At a leaf of the four-vertex path, the mutant spreads with probability 2/5,
-- dies with probability 1/10, and the state stays put with probability 1/2.
example (t : Finset (DoubleStar 1) → ℝ) (ht : IsAbsorptionTimeFunction 1 2 t) :
    t {leaf1 0} = 1 + 2 / 5 * t {center1, leaf1 0} + 1 / 2 * t {leaf1 0} := by
  have h := ht.2.2 {leaf1 0} (by decide) (by decide)
  have hu : (univ : Finset (DoubleStar 1)) = {center1, center2, leaf1 0, leaf2 0} := by decide
  have hf : (univ : Finset (Fin 1)) = {0} := by decide
  norm_num [hu, hf, totalFitness, neighbors, replace, fitness, ht.1] at h
  exact h.trans (by ring)

example (t : Finset (DoubleStar 1) → ℝ) (ht : IsAbsorptionTimeFunction 1 2 t) :
    (∑ v, t {v}) / 4 ≥ 1 / 8 := by
  convert absorption_time_ge 1 le_rfl 2 (by norm_num) t ht using 1
  norm_num

end DomainsTest.Biology.Ecology.DoubleStarAbsorption
