/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.FairQueueMergeLikelihood
public meta import CSLibExt.Algorithms.Lean.Probability.FairQueueMergeLikelihood

open MergeTail
#guard (tapes [true,false,true,false]).card == 2
#guard (tapes [true,true,false,false]).card == 4
#guard run 2 2 [true,true,true,true] == [true,true,false,false]
#guard (tags 2 2).card == 6
#guard ((tags 3 2).filter (fun w => [false,true,true] <:+ w)).card == 2
#guard ((tags 3 2).filter (fun w => [false,true,true,true] <:+ w)).card == 1
#guard ((tags 0 3).filter (fun w => tail w=3)).card == 1
