/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.NisanWigdersonDesignConstruction

/-!
# Tests: greedy construction of Nisan–Wigderson designs

The construction at the least universe size allowed for blocks of `11` points that meet in at most
`10` points, and the failure of the stated size on `11` points.
-/

open Cslib.NisanWigdersonDesign Cslib.NisanWigdersonDesignWanted

/-- For `n = 11` and `a = 10` the bound is `10 * 11 ^ 2 / 10 = 121 < 122`, and the size is
`⌊2 ^ (10 / 10)⌋ = 2`: two blocks, written with `2 * (122 + 2)` symbols. -/
example : IsDesign 122 11 10 (greedyDesign 122 11 10) ∧
    (encodeDesign 122 (greedyDesign 122 11 10)).length = 248 := by
  obtain ⟨_, _, _, _, _, _, h⟩ := nisan_wigderson_design
  obtain ⟨hd, hl, _⟩ := h 122 11 10 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  refine ⟨hd, ?_⟩
  rw [length_encodeDesign, hl]
  norm_num

/-- The hypothesis on `ℓ` cannot be dropped: on eleven points no design with these parameters has
two blocks. -/
example (S : List (Finset (Fin 11))) (hS : IsDesign 11 11 10 S) : S.length ≤ 1 := by
  by_contra! h
  have hu (i : Fin S.length) : S.get i = Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).1 ((hS.1 i).trans (Fintype.card_fin 11).symm)
  have h₁ := hS.2 ⟨0, by omega⟩ ⟨1, h⟩ (by simp)
  rw [hu, hu, Finset.inter_self, Finset.card_univ, Fintype.card_fin] at h₁
  omega
