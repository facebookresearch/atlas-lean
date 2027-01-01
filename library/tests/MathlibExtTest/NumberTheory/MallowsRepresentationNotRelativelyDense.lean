/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MallowsRepresentationNotRelativelyDense

open MetaMathlibExt MeasureTheory Set

-- The same nonempty factor is missing from some window of each positive length.
example : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), Irrational x →
    ∃ w : List MallowsLetter, InfiniteWord.IsFactor w (mallowsRep x) ∧ w ≠ [] ∧
      ∀ ℓ > 0, ∃ i, ∀ j, i ≤ j → j + w.length ≤ i + ℓ →
        InfiniteWord.factorList (mallowsRep x) w.length j ≠ w := by
  filter_upwards [mallowsRep_ae_not_relativelyDense] with x hx hirr
  obtain ⟨w, hw, hgap⟩ := hx hirr
  refine ⟨w, hw, ?_, ?_⟩
  · rintro rfl
    exact hgap ⟨1, by decide, fun i => ⟨i, le_rfl, by simp, by simp [InfiniteWord.factorList]⟩⟩
  intro ℓ hℓ
  by_contra! h
  exact hgap ⟨ℓ, hℓ, h⟩
