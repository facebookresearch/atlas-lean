/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.DengueWithinVectorPredatorPrey
import Mathlib.Tactic.NormNum

/-!
# Tests for the within-vector predator–prey model of dengue
-/

namespace DomainsTest.Biology.Epidemiology.DengueWithinVectorPredatorPrey

open Domains.Biology.Epidemiology.DengueWithinVectorPredatorPrey

-- All seven parameters equal to one.
private def ones : Parameters := ⟨1, 1, 1, 1, 1, 1, 1⟩

-- The origin is an equilibrium, but not a vector-free one.
example : IsEquilibrium ones 0 0 := by
  simp [IsEquilibrium, susceptibleRate, pathogenRate]

example : ¬ IsVectorFreeEquilibrium ones 0 0 := fun h => h.2.2 rfl

-- Vectors at the carrying capacity `v_c K = 1` without the pathogen are at equilibrium.
example : IsEquilibrium ones 1 0 := by
  norm_num [IsEquilibrium, susceptibleRate, pathogenRate, ones]

-- Without vectors, a unit pathogen population decays at the rate `δ = 1`.
example : pathogenRate ones 0 1 = -1 := by
  norm_num [pathogenRate, ones]

-- The theorem: no vector-free equilibrium, here at `(0, 1)` and `(0, -2)`.
example : ¬ IsVectorFreeEquilibrium ones 0 1 :=
  not_isVectorFreeEquilibrium ones (by norm_num [ones]) 0 1

example : ¬ IsVectorFreeEquilibrium ones 0 (-2) :=
  not_isVectorFreeEquilibrium ones (by norm_num [ones]) 0 (-2)

-- The page's form, with positive vector competence and positive pathogen, at `(0, 1)`.
example : ¬ IsVectorFreeEquilibrium ones 0 1 :=
  not_isVectorFreeEquilibrium_of_pos ones (by norm_num [ones]) (by norm_num [ones]) 0 1
    (by norm_num)

-- Without the condition `δ > 0` a vector-free equilibrium can exist: with `δ = 0` the point
-- `(0, 1)` is one.
example : IsVectorFreeEquilibrium { ones with δ := 0 } 0 1 := by
  refine ⟨⟨?_, ?_⟩, rfl, one_ne_zero⟩ <;> simp [susceptibleRate, pathogenRate]

end DomainsTest.Biology.Epidemiology.DengueWithinVectorPredatorPrey
