/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitivePairs.Certificates

open MetaMathlibExt.PrimitivePairs

example (F : Type) [Field F] [Fintype F] (h : Fintype.card F = 8) :
    ∃ x : F, IsPrimitiveRoot x (Fintype.card F - 1) ∧
      IsPrimitiveRoot (x + x⁻¹) (Fintype.card F - 1) := by
  have hq : 4 ≤ Fintype.card F := by rw [h]; decide
  by_contra hn
  obtain ⟨_, ht, hp, hc, ha⟩ := pair_of_card_ge_four
  exact hn (search_sound hq hn ht hp hc ha (by rw [h]; decide)
    (Finset.sort_toFinset _ _) F rfl)
