/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.IsolatedZeroTokens
public meta import MathlibExt.Combinatorics.Words.IsolatedZeroTokens

open ZeroTiles
#guard (words 4 2).length == 6
#guard decode [false,false,true] == none
#guard decode [true,false,true,false,true] == some [false,true,true]
