/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.ClosedLifetimeSlotOptimum
public meta import MathlibExt.Complexity.ClosedLifetimeSlotOptimum

open LiveSlots
#guard (live (Finset.range 3) id (fun i => i+1) 1).card == 2
#guard (live (Finset.range 3) id (fun i => i+1) 3).card == 1
#guard (live (Finset.range 3) id (fun i => i+1) 5).card == 0
