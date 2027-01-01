/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.Packing

open MetaMathlibExt.Complexity.NPComplete.CubicTile

-- The positive unit clause extends to an independent set of the target size.
example : ∃ s, Independent 1 1 [true, false] s ∧ 1 * 1 * 9179 ≤ s.card := by
  rw [independent_iff 1 1 (by decide), gridSat_iff]
  refine ⟨fun _ => true, fun i hi => ⟨0, by decide, ?_⟩⟩
  have : i = 0 := by omega
  subst i
  rfl

-- Opposite unit clauses on the same variable cannot reach the threshold.
example : ¬∃ s, Independent 2 1 [true, false, false, true] s ∧ 2 * 1 * 9179 ≤ s.card := by
  rw [independent_iff 2 1 (by decide), gridSat_iff]
  rintro ⟨a, h⟩
  obtain ⟨j, hj, hp⟩ := h 0 (by decide)
  obtain ⟨k, hk, hn⟩ := h 1 (by decide)
  have : j = 0 := by omega
  subst j
  have : k = 0 := by omega
  subst k
  cases e : a 0 <;> rw [e] at hp hn <;> contradiction

-- The neutral score exists even when the mask has no occurrences.
example (bits : List Bool) : ∃ s, Independent 1 1 bits s ∧ s.card = 8949 := by
  have h : Clear bits (∅ : Finset (Site 1 1)) := fun _ _ _ _ => by simp
  simpa using h.realize
