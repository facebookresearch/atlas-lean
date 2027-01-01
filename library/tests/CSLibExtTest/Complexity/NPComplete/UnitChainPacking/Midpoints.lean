/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Midpoints

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

example : 3 * prize 3 1 < budget 3 3 - budget 3 0 := by
  obtain ⟨hl, he⟩ := midpoint_bound 3 0 3 1 (by decide)
  exact lt_of_le_of_ne hl fun h => by have := he h; omega

example : Pauses 2 (fun i => i) (fun i => i + 1) := by
  constructor <;> intros <;> omega
