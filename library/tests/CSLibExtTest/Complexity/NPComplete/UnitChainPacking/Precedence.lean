/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Precedence

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
open MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

example : arcsFrom 0 (mask 2 ++ mask 1 ++ mask 3) = [(0, 1), (3, 4), (4, 5)] := by decide

example : ¬ Valid [1] [true] := by
  intro h
  exact Nat.lt_irrefl 1 (h.2 0 rfl)
