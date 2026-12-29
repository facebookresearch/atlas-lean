/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Rail

open MetaMathlibExt.Complexity.NPComplete.Kingdomino Reduction

/-- There exists a board with a sealed tower and `Front B 2`. -/
example : ∃ B, Sealed B ∧ Front B 2 := by
  obtain ⟨B, h, _, f⟩ := beginRail
  exact ⟨B, sealed_start h, f⟩
