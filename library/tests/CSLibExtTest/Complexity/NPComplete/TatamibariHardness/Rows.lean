/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Rows

open MetaMathlibExt.Complexity.NPComplete.Tatamibari

private def domino : TatamibariInstance := (1, 2, [(0, 0, 1)])

example : TatamibariFeasible domino := by
  have dense : DenseRows domino := ⟨by decide, by simp [domino]⟩
  let t : RowTiling domino := {
    row := fun _ => 0
    lo := fun _ => 0
    hi := fun _ => 2
    bounds := by decide
    unique := by decide
    cover := by decide
    mark := by decide
  }
  refine dense.feasible_iff.mpr ⟨t, ?_⟩
  rintro r b ⟨⟨j, _, _, e⟩, k, _, _, f⟩
  exact absurd (e.trans f.symm) (by decide : (2 : ℕ) ≠ 0)

-- Two tiles of width at least two in each four-cell row must meet in the middle.
example {i : TatamibariInstance} (t : RowTiling i)
    (h : ∀ r < 2, ∃ a < i.2.2.length, ∃ b < i.2.2.length,
      t.row a = r ∧ t.row b = r ∧ t.hi a ≤ t.lo b)
    (hw : i.2.1 = 4) : ¬t.NoFour := by
  have joint (r : ℕ) (hr : r < 2) : t.Joint r 2 := by
    obtain ⟨a, ha, b, hb, ra, rb, e⟩ := h r hr
    have := t.bounds a ha
    have := t.bounds b hb
    exact ⟨⟨a, ha, ra, by omega⟩, b, hb, rb, by omega⟩
  exact fun hf => t.noFour_iff_staggered.mp hf 0 2 (joint 0 (by decide)) (joint 1 (by decide))
