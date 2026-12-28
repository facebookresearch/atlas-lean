/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.NullableRuleSplitConvolution
public meta import CSLibExt.Computability.Languages.NullableRuleSplitConvolution

open RuleDeletion
#guard ways [(0,true),(0,false),(0,true)] [0,0] == 2
#guard ways [(0,true),(1,false),(0,true)] [0,0] == 0
#guard cuts (ways [(0,true)]) (ways [(0,true)]) [0] == 2
