/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Streaming.FixedSlotReservoirCoupling
public meta import CSLibExt.Algorithms.Lean.Streaming.FixedSlotReservoirCoupling

open SlotCouple
#guard count 2 2 2 == 2
#guard count 3 2 1 == 8
#guard count 3 0 1 == 0
#guard count 3 0 0 == 1
private def start (i : Fin 2) : Nat := i.val
#guard run id 2 2 (0,2,()) start 0 == 2
#guard run id 2 2 (0,2,()) start 1 == 1
#guard run id 2 2 (0,1,()) start 1 == 3
