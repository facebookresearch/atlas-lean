/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.UniformDifferenceBound

open MathlibExt.NumberTheory.SquarefreeBinomial

open Finset Filter
open scoped FourierTransform

example (B : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ R : ℕ in atTop, ∀ (Q Y m : ℝ) (a b : ℕ),
      1 ≤ Q → Q ^ (2 ^ B : ℕ) ≤ R → (R : ℝ) ^ 30 ≤ Y →
      0 ≤ Y → 0 ≤ m → R * Y ^ 3 ≤ m → m ≤ (R : ℝ) ^ B * Y ^ 3 →
      Y ≤ a → (b : ℝ) ≤ 2 * Y + 1 →
      ‖∑ i ∈ Ico a b, (𝐞 (m / (i : ℝ) ^ 3) : ℂ)‖ ≤ C * Y / Q := by
  obtain ⟨C, hC, h⟩ := reciprocal_form_bound B 3 (by decide)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with R hR
  intro Q Y m a b hq hQ hy hy' hm
  exact hR Q Y m _ a b hq hQ hy (ReciprocalForm.power (mul_nonneg (Nat.cast_nonneg _) hy') hm 3)
