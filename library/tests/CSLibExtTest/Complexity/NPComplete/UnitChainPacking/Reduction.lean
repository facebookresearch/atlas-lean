/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Reduction

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

example : Schedulable 2 (packedWeights 0 0 [0, 0, 0, 0]) (packedArcs 0 0 [0, 0, 0, 0])
    (limit 0 (target 0 0)) := by
  apply (schedulable_iff (as := [0, 0, 0, 0]) (P := 0) (b := 0) rfl rfl).mpr
  exact ⟨fun _ => 0, by decide, by decide⟩
