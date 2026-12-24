/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graphs.AntipodalLadderIndependentRungs
public meta import MathlibExt.Combinatorics.Graphs.AntipodalLadderIndependentRungs

open ChordPacking
#guard check (some false) (some false) [some true,some false]
#guard !(check (some false) (some false) [some true,some false,some true])
#guard check none none [some true,some false,some true]
example : (ladder 2).indepNum = 1 := indepNum_ladder le_rfl
example : (ladder 3).indepNum = 3 := indepNum_ladder (by decide)
example : (ladder 4).indepNum = 3 := indepNum_ladder (by decide)
