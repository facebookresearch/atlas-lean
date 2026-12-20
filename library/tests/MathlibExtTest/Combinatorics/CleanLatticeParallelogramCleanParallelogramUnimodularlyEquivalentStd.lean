/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CleanLatticeParallelogramCleanParallelogramUnimodularlyEquivalentStd

/-!
# Tests for the standard form of clean lattice parallelograms
-/

open MeasureTheory MetaMathlibExt

-- At the minimum area the bounds force the unique standard parameter.
example {u v : ℝ × ℝ} (hclean : IsCleanParallelogram u v)
    (harea : volume (latticeParallelogram u v) = 2) :
    UnimodularlyEquivalent (latticeParallelogram u v) (stdCleanParallelogram 1 2) := by
  obtain ⟨a, ha, han, _, hequiv⟩ :=
    cleanParallelogram_unimodularlyEquivalent_std (n := 2) hclean (by decide) harea
  have : a = 1 := by omega
  simpa [this] using hequiv

-- At area six, coprimality removes all the intermediate parameters.
example {u v : ℝ × ℝ} (hclean : IsCleanParallelogram u v)
    (harea : volume (latticeParallelogram u v) = 6) :
    ∃ (a : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) (b : ℤ × ℤ),
      (a = 1 ∨ a = 5) ∧ |M.det| = 1 ∧
        ∃ z ∈ latticeParallelogram u v, unimodularMap M b z = ((a : ℝ), 6) := by
  obtain ⟨a, ha, han, hcop, M, b, hdet, himage⟩ :=
    cleanParallelogram_unimodularlyEquivalent_std (n := 6) hclean (by decide) harea
  have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  have hvertex : ((a : ℝ), 6) ∈ stdCleanParallelogram a 6 := by
    exact ⟨0, 1, le_rfl, zero_le_one, zero_le_one, le_rfl, by simp⟩
  rw [← himage] at hvertex
  have habs : |M.det| = 1 := by
    rcases hdet with h | h <;> simp [h]
  refine ⟨a, M, b, ?_, habs, hvertex⟩
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact ((by decide : ¬ Nat.Coprime 2 6) hcop).elim
  · exact ((by decide : ¬ Nat.Coprime 3 6) hcop).elim
  · exact ((by decide : ¬ Nat.Coprime 4 6) hcop).elim
  · exact Or.inr rfl
