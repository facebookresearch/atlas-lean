/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Basic.Complex.Basic
import MathlibExt.Algebra.Polynomial.LinkedPellParameters

/-!
# Linked Pell parameters over the complex numbers
-/

open Polynomial

/-- Over `ℂ`, with `e = 3`, a nonzero constant `T₃` makes `W₁, W₂, W₃`, `T₁` and `T₂` constant. -/
example {T W : ℕ → ℂ[X]}
    (hlink : ∀ j, 1 ≤ j → j < 3 →
      T (j + 1) = W (j + 1) * ∏ k ∈ Finset.Icc 1 j, ((T k ^ 2 - 1) * W k))
    (hT : T 3 = C 5) : (∃ a, W 1 = C a) ∧ (∃ a, T 2 = C a) := by
  obtain ⟨hW, hT'⟩ := linkedPellParameters_eq_C hlink (by norm_num) le_rfl (by norm_num) hT
  exact ⟨hW 1 (by simp), hT' 2 (by simp)⟩

/-- The smallest case `N = 2`: `T₂ = W₂ (T₁ ^ 2 - 1) W₁` a nonzero constant forces `T₁` constant. -/
example {T W : ℕ → ℂ[X]}
    (hlink : ∀ j, 1 ≤ j → j < 2 →
      T (j + 1) = W (j + 1) * ∏ k ∈ Finset.Icc 1 j, ((T k ^ 2 - 1) * W k))
    (hT : T 2 = C (-2)) : ∃ a, T 1 = C a :=
  (linkedPellParameters_eq_C hlink le_rfl le_rfl (by norm_num) hT).2 1 (by simp)

/-- The constants `T₁ = 0`, `W₁ = 1` and `W₂ = 2` are linked, with `T₂ = -2`. -/
example : (C 2 : ℂ[X]) * ∏ _k ∈ Finset.Icc 1 1, (((C 0 : ℂ[X]) ^ 2 - 1) * C 1) = C (-2) := by
  simp
