/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.NullablePositionRuleFibers
public meta import CSLibExt.Computability.Languages.ContextFree.NullablePositionRuleFibers

open NullableSlots
#guard separated [true,false,true] == [true,false,false,true,false]
#guard decode [true,true,false] == none
#guard decode [] == some []
