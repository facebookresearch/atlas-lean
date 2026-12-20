/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.AdaptiveCoinUnreadSuffixFibers
public meta import MathlibExt.Complexity.AdaptiveCoinUnreadSuffixFibers

open UnreadCoins Tree
private def t : Tree Nat := flip (stop 3) (flip (stop 4) (stop 3))
#guard run t [true] == none
#guard run t [false,true,false] == some (3,[true,false])
#guard prefixes 3 t 2 == 1
