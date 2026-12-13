/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.CyclicFirstSuccessSurvivalCalibration
public meta import CSLibExt.Algorithms.Lean.Probability.CyclicFirstSuccessSurvivalCalibration

open RingStop
-- Compare the two masses inferred from the two terminal bins with nonuniform rates and starts.
private def fail (b : Bool) : ℚ := if b then 1/4 else 1/2
private def start (b : Bool) : ℚ := if b then 1/3 else 2/3
private def hit (b : Bool) := (1-fail b)*reach (!·) start fail 2 b
#guard hit false == 3/8 && hit true == 1/2
#guard (hit false/(1-fail false)-fail true*(hit true/(1-fail true)))/(1-1/8) == start false
