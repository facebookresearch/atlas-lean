/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.FifoStackTransferLedger
public meta import CSLibExt.Computability.Machines.FifoStackTransferLedger

open QueueTransfers
#guard execute [some 2,none,none,some 4] [0] [1] == ([some 0,some 1],[2],[4],2)
#guard execute [none,none] ([] : List Nat) [] == ([none,none],[],[],0)
