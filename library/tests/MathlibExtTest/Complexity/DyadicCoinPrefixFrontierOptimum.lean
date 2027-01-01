/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.DyadicCoinPrefixFrontierOptimum
public meta import MathlibExt.Complexity.DyadicCoinPrefixFrontierOptimum

open CoinFrontier
#guard fill 4 4 7 == [4,3,0,0]
#guard mixed 4 (fill 4 4 8) == 0
#guard mixed 4 [2,2,2,1] == 4
