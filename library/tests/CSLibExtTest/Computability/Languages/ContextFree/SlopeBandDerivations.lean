/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.SlopeBandDerivations
public meta import CSLibExt.Computability.Languages.ContextFree.SlopeBandDerivations

open SlopeBand
#guard yieldWord [true,false] == yieldWord [false,true]
#guard ((choices 4).map yieldWord).count (List.replicate 4 false ++ List.replicate 6 true) == 6
#guard yieldWord [] == []
