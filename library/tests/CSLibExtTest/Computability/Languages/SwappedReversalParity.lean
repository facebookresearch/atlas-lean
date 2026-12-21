/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.SwappedReversalParity
public meta import CSLibExt.Computability.Languages.SwappedReversalParity

#guard [0,1,2,3,4].swapPairs == [1,0,3,2,4]
#guard ([2,1,2]:List Nat).reverse.swapPairs != ([2,1,2]:List Nat).swapPairs.reverse
#guard ([7,7,7]:List Nat).reverse.swapPairs == ([7,7,7]:List Nat).swapPairs.reverse
