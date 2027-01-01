/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.Combinatorics.ErdosLovaszCoverFamily.Sampling

open MathlibExt.Combinatorics.ErdosLovaszCoverFamily Finset

-- A singleton side may be below the threshold for a large box. The same sample
-- realizes every prescribed value there and avoids a value on every other side.
example : ∃ C : ℕ, ∀ P : ℕ, 10000 ≤ P → ∃ F : Finset (Fin 12 → Fin P), F.card ≤ C * P ∧
    ∀ (j : Fin 12) (x : Fin P) (y : Fin 12 → Fin P),
      ∃ t ∈ F, t j = x ∧ ∀ i, i ≠ j → t i ≠ y i := by
  obtain ⟨C, h⟩ := sample_boxes
  refine ⟨C, fun P hP ↦ ?_⟩
  obtain ⟨F, hF, hit⟩ := h (P := P) (fun _ : Fin 12 ↦ Fin P) (Fintype.card_fin _)
    (by omega) (by intro; rw [Fintype.card_fin]; omega) (by intro; rw [Fintype.card_fin]; omega)
  refine ⟨F, hF, fun j x y ↦ ?_⟩
  let B := fun i ↦ if i = j then {x} else univ.erase (y i)
  have hc : ∑ i ∈ univ.erase j, (Fintype.card (Fin P) - (B i).card) ≤ 24 * 1 := by
    refine (sum_le_sum (g := fun _ ↦ 1) ?_).trans ?_
    · intro i hi
      simp only [B, ite_eq_right (mem_erase.mp hi).1, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin]
      omega
    · simp
  obtain ⟨t, ht, htB⟩ := hit B (.inr ⟨j, 1, le_rfl, by omega, by simp [B], hc⟩)
  exact ⟨t, ht, by simpa [B] using htB j, fun i hi ↦ by simpa [B, hi] using htB i⟩
