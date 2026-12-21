/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.UniformHitting
import Mathlib.Tactic.NormNum

/-! # Uniform hitting probabilities for a two-state walk -/

namespace UniformHittingTest

-- From false there is a choice between retrying and entering the target. The chance of a hit
-- by two steps is 3/4, not 1, even though the infinite-horizon hitting probability is one.
example : Finset.uniformHitBy (fun _ : Bool => {false, true}) {true} 2 false = 3 / 4 := by
  classical
  norm_num [Finset.uniformHitBy, Finset.expect_eq_sum_div_card]

-- A sink outside the target is not silently counted as a hit.
example : Finset.uniformHitBy (fun _ : Bool => ∅) {true} 7 false = 0 := by
  classical
  simp [Finset.uniformHitBy]

end UniformHittingTest
