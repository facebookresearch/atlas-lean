/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.CyclicFirstAvailableAnchorInverse
public meta import CSLibExt.Algorithms.Lean.Probability.CyclicFirstAvailableAnchorInverse

open AnchorScan
private def masses (k : Nat) : ℚ := if k=0 then 1/4 else 1/2
#guard arc masses 0 == 0
#guard arc masses 2 == 3/4
