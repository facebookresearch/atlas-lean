/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.BookLayout

open MetaMathlibExt.Complexity.NPComplete.CubicTile.Book

-- The port pairs keep their internal order as the physical traversal reverses.
example : pos false 18 = 0 ∧ pos false 19 = 1 ∧ pos true 18 = 4 ∧ pos true 19 = 5 := by
  decide +kernel

example : pos false 469 = 469 ∧ pos true 470 = 470 := by decide +kernel

-- Neither the first nor the last split can meet a port on the upper page.
example (odd : Bool) (i : ℕ) (hi : i < 79) :
    8 ≤ (interval odd (middle i)).1 := by
  have hm : middle i ∈ upper odd := by
    apply List.mem_map.mpr
    exact ⟨i, List.mem_range.mpr (by rw [(splits_spec odd).1]; exact hi), rfl⟩
  exact ((upper_page odd).1 _ hm).1

example (odd : Bool) (e f : ℕ × ℕ)
    (he : e ∈ (lower odd).map Prod.snd) (hf : f ∈ (lower odd).map Prod.snd)
    (h₁ : (interval odd e).1 < (interval odd f).1)
    (h₂ : (interval odd f).1 < (interval odd e).2) :
    (interval odd f).2 ≤ (interval odd e).2 :=
  (lower_page odd).2 e he f hf h₁ h₂
