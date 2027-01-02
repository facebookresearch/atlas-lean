/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Lookup

open MetaMathlibExt.Complexity.NPComplete.Tatamibari Block

-- In a board for one variable the two margin strips are 129 columns apart.
example (p : ℕ → ℕ → Option Bool) :
    framedAt 1 p 0 0 = .margin ∧ framedAt 1 p 0 129 = .margin ∧
      framedAt 1 p 0 1 = .blank := by
  exact ⟨rfl, rfl, rfl⟩

-- The second clause starts with its own reset row.
example (p : ℕ → ℕ → Option Bool) :
    framedAt 2 p (1 + clauseHeight 2) 33 = limitAt false 32 := by
  rfl

-- The result of direct lookup has exactly the original feasibility criterion.
example (p : ℕ → ℕ → Option Bool) :
    TatamibariFeasible (render (1 + clauseHeight 2 * 3) (64 * (2 + 1) + 2) (framedAt 2 p)) ↔
      ∃ v : List Bool, v.length = 2 ∧ ∀ i < 3, accumulate (p i) 0 false v := by
  rw [render_framedAt]
  exact (board_enclosed 2 p 3).2
