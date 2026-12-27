/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.SignedSubsetPairCollisionLedger
public meta import MathlibExt.Complexity.SignedSubsetPairCollisionLedger

open PairDifference
#guard counts [2,2] 0 == 6
#guard counts [0,-1] 0 == 8
#guard counts [2,-1] 3 == 1
