/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Topology.Instances.Real.Lemmas
import CSLibExt.Combinatorics.RandomThreeSatDiazKirousisMitschePerezUpperBoundWanted

/-!
# Consequences of the random 3-SAT upper bound

Check the limit at density 4.5 and an eventual probability estimate at density 4.4901.
-/

namespace CSLibExtTest.Combinatorics.RandomThreeSatDiazKirousisMitschePerezUpperBoundWanted

open CSLibExt.Combinatorics.RandomThreeSat
open MathlibExt.Combinatorics.RandomThreeSatWanted
open Filter

example : Tendsto (fun n : ℕ => satProb n ⌊(9 / 2 : ℝ) * n⌋₊) atTop (nhds 0) :=
  diazKirousisMitschePerezUpperBound_wanted _ (by norm_num)

example : ∀ᶠ n : ℕ in atTop, satProb n ⌊(44901 / 10000 : ℝ) * n⌋₊ < 1 / 100 := by
  have h := diazKirousisMitschePerezUpperBound_wanted (44901 / 10000) (by norm_num)
  exact h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 100)

end CSLibExtTest.Combinatorics.RandomThreeSatDiazKirousisMitschePerezUpperBoundWanted
