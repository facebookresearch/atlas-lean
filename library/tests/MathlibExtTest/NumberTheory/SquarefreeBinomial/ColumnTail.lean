/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.ColumnTail

open MathlibExt.NumberTheory.SquarefreeBinomial

open Filter Finset

example {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ N : ℕ, ((column k N).card : ℝ) ≤ ε * N := by
  filter_upwards [middle_tail hε] with k hk
  intro N
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hk N)
  intro n hn
  obtain ⟨hn', hkn, _⟩ := mem_filter.mp hn
  rw [mem_range] at hn'
  exact mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨le_rfl, by omega⟩, hn⟩
