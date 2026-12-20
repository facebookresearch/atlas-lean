/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCoincidence
import all Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

-- Matching only the cherry counts of independent five-leaf draws gives 5/9, rather than
-- the shape coincidence probability 2/9. Four of the five shapes have two cherries.
example : mass 5 1 ^ 2 + mass 5 2 ^ 2 = 5 / 9 ∧
    coincidence 5 < mass 5 1 ^ 2 + mass 5 2 ^ 2 := by
  have hc : Fintype.card (RankedHistory 5) = 180 := by rw [card_rankedHistory]; rfl
  have h1 : mass 5 1 = (massNum 3 1 : ℚ) / Fintype.card (RankedHistory 5) := mass_fast 3 1
  have h2 : mass 5 2 = (massNum 3 2 : ℚ) / Fintype.card (RankedHistory 5) := mass_fast 3 2
  rw [coincidence_five, h1, h2, show massNum 3 1 = 60 by decide +kernel,
    show massNum 3 2 = 120 by decide +kernel, hc]
  norm_num

-- The stopping event compares unordered ranked shapes, not the original leaf labels.
example : (((randomJoining 6).prod (randomJoining 6))
    {p : RankedHistory 6 × RankedHistory 6 | p.1.rankedTreeShape = p.2.rankedTreeShape}).toReal =
    16 / 225 := by
  rw [randomJoining_coincidence 5, coincidence_six]
  norm_num
