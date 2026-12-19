/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.HanoiWordIndex
public meta import MathlibExt.Combinatorics.Words.HanoiWordIndex

open HanoiWord
#guard expand [1,2,3] == [3,2,3,1,3,2,3]
#guard readAt [1,2,3] 3 == some 1
#guard readAt [1,2,3] 6 == some 3
#guard readAt [1,2,3] 7 == none
#guard readAt (List.replicate 40 true) (2^40-2) == some true
example (w : List Bool) : readAt w (expand w).length = none := by rw [lookup]; simp
