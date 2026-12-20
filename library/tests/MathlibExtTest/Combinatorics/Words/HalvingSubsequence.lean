/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.HalvingSubsequence
public meta import MathlibExt.Combinatorics.Words.HalvingSubsequence

open HalvingSubsequence
#guard evens [1,2,3,4,5] == [2,4]
#guard sample [1,2,3,4,5,6,7,8,9] == [1,2,4,8]
#guard sample (List.range 7) == [0,1,3]
#guard sample (List.range 8) == [0,1,3,7]
#guard sample ([] : List Bool) == []
example (w : List Bool) : (sample w).length = w.length.size := (profile w).2
