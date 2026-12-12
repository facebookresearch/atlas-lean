/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.AlphabeticDepthCellPacking
public meta import CSLibExt.Computability.Languages.AlphabeticDepthCellPacking

open DepthCells
#guard scan 2 [2,1,2] 0 == ([0,1,4],5)
#guard scan 2 [1,2,2] 0 == ([0,2,3],4)
example : ¬∃ ps,Legal 2 [2,1,2] ps 0 4 := fun h => (by decide : ¬5≤4) (((packing ..).1 4).1 h)
