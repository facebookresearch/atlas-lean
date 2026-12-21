/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.SwappedReversalParity
public meta import MathlibExt.Combinatorics.Words.SwappedReversalParity

open SwapRev
#guard swap [0,1,2,3,4] == [1,0,3,2,4]
#guard swap ([2,1,2]:List Nat).reverse != (swap [2,1,2]).reverse
#guard swap ([7,7,7]:List Nat).reverse == (swap [7,7,7]).reverse
