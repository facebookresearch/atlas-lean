/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.NonAveragingSetSizeQuarterExponent
import MathlibExt.Combinatorics.NonAveragingSetSizeQuarterExponent.WordCover

/-! # Tests for non-averaging sets and signed subset-sum corrections -/

open MathlibExt.Combinatorics.NonAveragingSetSizeErdosProblem186Wanted
open NonAveraging Finset Filter

example : IsNonAveraging ∅ := by simp [IsNonAveraging]

-- No two other elements average to four, but three do.
example : ¬IsNonAveraging {1, 2, 4, 9} := by
  intro h
  exact h 4 (by decide) {1, 2, 9} (by decide) (by decide) (by decide)

-- The two indices may have the same value. A signed word can also repeat one index.
example : (2 : ℤ) ∈ sums (fun _ ↦ (1 : ℤ)) {0, 1} := by
  exact mem_sums.mpr ⟨{0, 1}, Subset.refl _, by norm_num⟩

example : Word (fun n ↦ (n : ℤ)) {3} 2 (-6) := by
  simpa using (Word.letter (f := fun n ↦ (n : ℤ)) (mem_singleton_self 3)).zsmul (-2)

-- The endpoints have distance two, so a nonintegral scale gives an integral minor.
example : |(1 / 2 : ℝ) * (frame (fun a (_ : Fin 1) ↦ (a : ℝ)) ![1, 3]).det| = 1 := by
  have h₀ (a : ℕ) : hom (fun _ : Fin 1 ↦ (a : ℝ)) 0 = (a : ℝ) :=
    Fin.snoc_castSucc (α := fun _ ↦ ℝ) 1 _ 0
  have h₁ (a : ℕ) : hom (fun _ : Fin 1 ↦ (a : ℝ)) 1 = 1 :=
    Fin.snoc_last (α := fun _ ↦ ℝ) 1 _
  rw [Matrix.det_fin_two]
  simp only [frame, Matrix.of_apply, h₀, h₁]
  norm_num

example (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    (∃ A ⊆ Icc 1 N, IsNonAveraging A ∧ (N : ℝ) ^ ((1 : ℝ) / 4 - ε) ≤ A.card) ∧
    ∀ A ⊆ Icc 1 N, IsNonAveraging A → (A.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4 + ε) :=
  nonAveragingMaxSizeQuarterExponent_holds ε hε

#print axioms nonAveragingMaxSizeQuarterExponent_holds
