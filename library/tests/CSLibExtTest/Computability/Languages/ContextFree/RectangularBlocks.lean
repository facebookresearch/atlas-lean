/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.RectangularBlocks
public meta import CSLibExt.Computability.Languages.ContextFree.RectangularBlocks

open RectangularBlocks
#guard word 0 == []
#guard word 1 == [false,true]
#guard word 2 == [false,true,true,false,true,true]
#guard (word 4).length == 20
#guard (word 5).count false == 5
example (i j : Nat) (h : word i = word j) : i = j := by
  simpa only [(profile i).2,(profile j).2] using congrArg (List.count false) h
