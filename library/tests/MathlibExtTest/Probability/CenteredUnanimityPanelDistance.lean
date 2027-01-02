/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CenteredUnanimityPanelDistance
import Mathlib.Tactic

/-! # Distance between centered unanimity readout tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetition, pp. 22–23. Vadhan amplifies algorithms with independent repeated answers. The three-bank unanimity comparison code and its sharp distance are derived here. -/

namespace CenteredUnanimityPanelDistanceTest
open MathlibExt.Probability.CenteredUnanimityPanelDistance

example : dist (fun i : Bool ↦ if i then 1 else -1) (fun i ↦ if i then -1 else 1) 0=4 := by
  norm_num [MathlibExt.Probability.CenteredUnanimityPanelDistance.dist,Fintype.sum_bool]

end CenteredUnanimityPanelDistanceTest
