/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.OptimisticHedgeRVU
import Mathlib.Tactic.NormNum

/-!
# Tests for the RVU property of optimistic algorithms

* With two actions and step size `1/2`, some online algorithm following the optimistic Hedge
  update has the RVU property with `α = 2 log 2`, `β = 1/2` and `γ = 1/2`.
* The step size `1/2` is the largest one for which `β ≤ γ`: `η = 1` fails it.
* For step size `1`, the linear rate `c` of the regret against the alternating losses is positive.
-/

namespace CSLibExtTest.GameTheory.OptimisticHedgeRVU

open Cslib.GameTheory.OptimisticHedgeRVU

example : ∃ A : SimplexAlgorithm 2, HasRVUProperty A (2 * Real.log 2) (1 / 2) (1 / 2) := by
  obtain ⟨⟨A, hA0, hA1, hA⟩, hall⟩ :=
    rvu_optimisticFTRL_optimisticHedge.{0}.2.2.2.1 2 le_rfl (1 / 2)
    (by norm_num) le_rfl
  refine ⟨A, ?_⟩
  have h := hall A hA0 hA1 hA
  convert h using 2 <;> norm_num
  ring

example : ¬ ((1 : ℝ) ≤ 1 / (4 * 1)) := by
  rw [rvu_optimisticFTRL_optimisticHedge.{0}.2.2.1 1 one_pos]
  norm_num

example : 0 < ((1 + Real.exp (-1))⁻¹ + (1 + Real.exp (-(2 * 1)))⁻¹ - 1) / 2 :=
  (rvu_optimisticFTRL_optimisticHedge.{0}.2.2.2.2 1 one_pos).1

end CSLibExtTest.GameTheory.OptimisticHedgeRVU
