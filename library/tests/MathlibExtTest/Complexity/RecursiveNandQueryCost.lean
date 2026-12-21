/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RecursiveNandQueryCost
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity.QueryAlgorithms Finset
open scoped BigOperators

-- The bound at four leaves is uniform over all sixteen inputs.
example (x : NandInput 2) : (𝔼 c : NandCoins 2, ((runNand 2 x c).2 : ℝ)) ≤ 3 := by
  obtain ⟨_,_,_,_,h⟩ := recursive_nand_cost_bound
  exact h x
