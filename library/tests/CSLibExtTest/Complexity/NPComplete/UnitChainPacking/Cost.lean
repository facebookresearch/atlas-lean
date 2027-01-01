/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Cost

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

example : Pauses 2 (before 6 (fun i => i + i / 5)) (after 6 (fun i => i + i / 5)) := by
  apply Steps.pauses
  · intro k _
    dsimp only
    omega
  · decide
  · intro k hk
    change k < 14 at hk
    change k + k / 5 < 16
    omega
