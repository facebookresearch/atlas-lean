/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.FourierReflection

open MathlibExt.NumberTheory.SquarefreeBinomial

example (f : C(AddCircle (1 : ℝ), ℂ)) :
    ∃ I : Finset ℤ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (S : Finset ℕ) (x : ℕ → AddCircle (1 : ℝ)),
      (∀ n ∈ I, n ≠ 0 → ‖∑ i ∈ S, fourier n (x i)‖ ≤ δ * S.card) →
      ‖∑ i ∈ S, (f (x i) - f (-x i))‖ ≤ 1 / 100 * S.card := by
  obtain ⟨I, δ, hδ, h⟩ := fourier_reflection f (by norm_num : (0 : ℝ) < 1 / 100)
  refine ⟨I, δ, hδ, fun S x hx => ?_⟩
  simpa using h S x 0 hx
