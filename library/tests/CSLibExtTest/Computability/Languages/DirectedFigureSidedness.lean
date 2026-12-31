/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.DirectedFigureSidedness

/-! # Tests for `DirectedFigureSidedness` -/

open Cslib.DirectedFigure

example {α : Type*} [Finite α] [Nonempty α]
    (X : Finset (UpToTranslation α)) (hX : IsCode X) :
    IsTwoSided X ↔ ¬ ∃ n : ℝ × ℝ, n ≠ 0 ∧ ∀ x ∈ X,
      0 < n.1 * (x.translationVector.1 : ℝ) + n.2 * (x.translationVector.2 : ℝ) :=
  isTwoSided_iff_no_open_halfPlane X hX

example {α : Type*} [Finite α] [Nonempty α]
    (X : Finset (UpToTranslation α)) (hX : IsCode X)
    (x : UpToTranslation α) (hx : x ∈ X) (hv : x.translationVector = 0) :
    IsTwoSided X := by
  rw [isTwoSided_iff_no_open_halfPlane X hX]
  rintro ⟨n, _, hpos⟩
  have := hpos x hx
  simp [hv] at this
