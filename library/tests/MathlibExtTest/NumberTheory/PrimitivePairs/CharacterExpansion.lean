/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitivePairs.CharacterExpansion

open MetaMathlibExt.PrimitivePairs
open MetaMathlibExt.PrimitiveSum (weight)

variable {F : Type} [Field F]

example (η : ℕ → MulChar F ℂ) : weight η ∅ 0 = 0 := by simp [weight]

example (η : ℕ → MulChar F ℂ) {x : F} (hx : x ≠ 0) : weight η ∅ x = 1 := by
  simp [weight, hx]

example [Fintype F] (hq : 2 ≤ Real.sqrt (Fintype.card F)) (η : ℕ → MulChar F ℂ)
    (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : MulChar F ℂ) :
    ‖∑ x : F, (weight η ∅ x * weight η ∅ (x + x⁻¹) : ℝ) * (χ x * ψ (x + x⁻¹) : ℂ)‖ ≤
      2 * Real.sqrt (Fintype.card F) := by
  simpa [hχ] using weighted_bound hq η ∅ (by simp) χ ψ (by simp) (by simp)
