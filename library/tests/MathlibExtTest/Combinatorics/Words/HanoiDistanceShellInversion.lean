/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.HanoiDistanceShellInversion
public meta import MathlibExt.Combinatorics.Words.HanoiDistanceShellInversion

open HanoiShell
#guard decode [false,false,false] 5 == [true,false,true]
#guard dist (expand [false,false,false]) (expand [true,false,true]) == 5
#guard [0,1,2,3].map (decode [true,true]) == [[true,true],[false,true],[true,false],[false,false]]
