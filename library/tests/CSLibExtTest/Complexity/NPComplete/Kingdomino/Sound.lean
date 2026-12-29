/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Sound

open MetaMathlibExt.Complexity.NPComplete.Kingdomino Reduction

/-- A self-loop can never collect the full score, even with spare selectors. -/
example (n : ℕ) : ¬KingdominoFeasible (instanceOf (n + 1) [(0, 0)]) := by
  intro h
  obtain ⟨f, hf⟩ := coloring_of_feasible (by simp) h
  exact hf (0, 0) (by simp) rfl
