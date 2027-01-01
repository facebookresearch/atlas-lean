/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DisjointUnitSums.SlopeExpansion

/-! # Extracting four witnesses for each residue -/

open Finset MathlibExt.NumberTheory.DisjointUnitSums
open scoped Pointwise

example {p : ℕ} [Fact p.Prime] (B : Finset (ZMod p)) (hb : 1 < B.card)
    (hs : 2 * B.card ^ 2 ≤ p) (hl : 16 * p ^ 3 < B.card ^ 8) (a : ZMod p) :
    let C := tripleDifference B
    ∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, ∃ w ∈ C, x * y + z + w = a := by
  let C := tripleDifference B
  have h : a ∈ C * C + C + C := by
    rw [show C * C + C + C = univ from tripleDifference_cover B hb hs hl]
    exact mem_univ _
  obtain ⟨u, hu, w, hw, rfl⟩ := mem_add.mp h
  obtain ⟨v, hv, z, hz, rfl⟩ := mem_add.mp hu
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hv
  exact ⟨x, hx, y, hy, z, hz, w, hw, rfl⟩
