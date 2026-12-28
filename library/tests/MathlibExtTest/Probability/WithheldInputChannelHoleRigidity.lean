/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WithheldInputChannelHoleRigidity
import Mathlib.Tactic

/-! # Hidden input priors from a directory of conditional outputs

Vadhan estimates an oracle average. These are multiple conditional averages of unobserved channel
rows with no knowledge of their mixing weights.

Source: [Salil P. Vadhan, *Pseudorandomness* (§2.3.1, Computational Problem 2.23, p.
24)][vadhan2012pseudorandomness]. -/

namespace WithheldInputChannelHoleRigidityTest
open MathlibExt.Probability.WithheldInputChannelHoleRigidity

example : deck (fun _ : Bool ↦ 1/2) (fun i j : Bool ↦ if i=j then 1/2 else 0) true false=1 := by
  norm_num [deck,Fintype.sum_bool]

end WithheldInputChannelHoleRigidityTest
