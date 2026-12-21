/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.ShortCircuitChildOrder
public meta import MathlibExt.Complexity.ShortCircuitChildOrder

open ChildOrder
#guard best (.gate true (.leaf [true,true]) (.leaf [false,false])) == 4
#guard best (.gate false (.leaf [true]) (.leaf [false,false])) == 2
#guard counts (.gate true (.leaf [true,false]) (.leaf [true,false])) == (3,1)
