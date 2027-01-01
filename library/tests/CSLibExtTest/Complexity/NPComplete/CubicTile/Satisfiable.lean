/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.Satisfiable

open MetaMathlibExt.Complexity.NPComplete.CubicTile

example : mate (m := 1) (n := 1) (0, 0) = (0, 0) := rfl

example : mate (m := 4) (n := 1) (0, 0) = (0, 0) ∧
    mate (m := 4) (n := 1) (1, 0) = (2, 0) ∧
    mate (m := 4) (n := 1) (2, 0) = (1, 0) ∧
    mate (m := 4) (n := 1) (3, 0) = (3, 0) := by decide

-- A single unpaired cell has a genuine tail edge.
example : ¬TailFree (fun _ : Coord 1 1 => {469, 470}) := by
  intro h
  exact (h (0, 0)).1 (by simp) (by simp)

example : ¬Compatible {203} 202 {18} 18 := by
  simp [Compatible]

-- The two ports agree, even though the first one is in an odd row.
example : Compatible {177} 176 {41} 40 := by
  simp [Compatible]

-- No signal can leave an empty row true, regardless of the local encoding.
example {active : Coord 1 1 → ℕ × ℕ → Prop}
    (hl : LocalPacking [false, false] active) :
    ¬∃ s, SitePacking active s ∧ 1 * 1 * 230 ≤ ∑ x, (s x).card := by
  rw [sitePacking_iff (by decide) hl, gridSat_iff]
  rintro ⟨a, ha⟩
  obtain ⟨j, hj, hh⟩ := ha 0 (by decide)
  have : j = 0 := by omega
  subst j
  contradiction
