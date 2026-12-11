/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.DiscardedBitHalvingToll
public meta import MathlibExt.Complexity.DiscardedBitHalvingToll

open HalvingToll
#guard charges 10 45 == [45,22,11]
#guard decode 5 [1,0,1] == 45
#guard (charges 10 10).isEmpty
