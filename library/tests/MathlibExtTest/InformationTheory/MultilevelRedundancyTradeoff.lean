/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MultilevelRedundancyTradeoff
import Mathlib.Tactic.NormNum

open InformationTheory.MultilevelTradeoff Finset

-- Target 1/8: the three loss terms are 1/4 each. The actual width-weighted design subtracts
-- 2δ, giving redundancy 1/2 with widths 1/4, 1/2 and outer rates 1/2, 3/4.
example : balanced 2 (1 / 2) 0 = 1 / 4 ∧ balanced 2 (1 / 2) 1 = 1 / 2 ∧
    loss 2 (1 / 8) (balanced 2 (1 / 2)) = 3 / 4 ∧
    1 - ((1 / 4 : ℝ) * (1 / 2) + (1 / 2) * (3 / 4)) = 1 / 2 := by
  norm_num [loss, balanced, sum_range_succ]

-- At the smaller distance 1/64, even the loose two-level bound 3/16 strictly beats the
-- one-level Singleton redundancy 2·(1/8)−1/64, not just its leading asymptotic term.
example : loss 2 (1 / 64) (balanced 2 (1 / 4)) < 1 - (1 - 1 / 8 : ℝ)^2 := by
  norm_num [loss, balanced, sum_range_succ]

-- Actual nested binary encoder: the first symbol can change one position, whereas changing
-- the second alone always changes both. Two outer repetitions double each distance.
private def E (v : Fin 2 → Bool) : Fin 2 → Bool := ![v 1, xor (v 0) (v 1)]
private def O (_ : Fin 2) (b : Bool) (_ : Fin 2) := b
private def Z : Fin 2 → Bool := fun _ ↦ false
example : hammingDist (compose O E Z) (compose O E ![true, false]) = 2 ∧
    hammingDist (compose O E Z) (compose O E ![false, true]) = 4 := by decide
