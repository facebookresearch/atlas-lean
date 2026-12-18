/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.CommonSubsequenceIndexPairCensus
public meta import MathlibExt.Combinatorics.Words.CommonSubsequenceIndexPairCensus

open PairedPicks
#guard census [0,0,1] [0,0] 1 == 4
#guard census [0,0,1] [0,0] 2 == 1
#guard census [0,0,1] [0,0] 3 == 0
#guard census ([] : List Bool) [] 0 == 1
