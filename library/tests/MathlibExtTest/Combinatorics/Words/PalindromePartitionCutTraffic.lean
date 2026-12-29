/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.PalindromePartitionCutTraffic
public meta import MathlibExt.Combinatorics.Words.PalindromePartitionCutTraffic

open PalCuts
#guard score [0,1,0,1] == 2
#guard (opts [0,1,0,1]).card == 2
#guard score ([] : List Bool) == 0
