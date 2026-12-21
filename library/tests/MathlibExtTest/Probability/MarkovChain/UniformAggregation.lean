/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.UniformAggregation
import Mathlib.Tactic.NormNum

/-! # Tests for source-cell averaging -/

open Finset ProbabilityTheory.StateAggregation

private def cells : Bool → Finset (Fin 3)
  | false => {0, 1}
  | true => {2}

-- A transition out of just one of two fine states contributes half its rate. The reverse
-- transition comes from a singleton and is not halved.
private def rates (i j : Fin 3) : ℝ := if i = 2 ∧ j = 1 then 6 else if i = 0 ∧ j = 2 then 5 else 0

example : blockRate cells rates true false = 3 ∧ blockRate cells rates false true = 5 := by
  norm_num [blockRate, cells, rates, Finset.sum_insert]

example (a b : ℝ) : cellMass cells (fun x => if x = 2 then b else a) false = 2 * a := by
  simp [cellMass, cells, two_mul]
