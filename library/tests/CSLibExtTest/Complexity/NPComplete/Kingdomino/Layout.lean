/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Layout

open MetaMathlibExt.Complexity.NPComplete.Kingdomino

/-- A side contact can be two levels above the terminal, on the far edge of the strip. -/
example : Ready [((2, 1), 8, 0), ((5, 3), 10, 0)] 8 2 := by
  refine ⟨1, by decide, ⟨0, by simp⟩, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  decide
