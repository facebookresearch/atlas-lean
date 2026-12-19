/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.IntegerZeroSurjection

/-! # A negative level on a positive tail and two false implications -/

open Set Bornology Real

namespace IntegerZeroSurjectionTest

-- Even on a distant positive tail, some noninteger input has a prescribed negative value.
example : ∃ x : ℝ, 100 ≤ x ∧ x * sin (x * π) = -17 ∧ ∀ k : ℤ, x ≠ k := by
  have hmem : (-17 : ℝ) ∈ (fun x : ℝ ↦ x * sin (x * π)) '' Ici 100 := by
    rw [image_mul_sin_pi_Ici]; exact mem_univ _
  obtain ⟨x, hx, he⟩ := hmem
  refine ⟨x, hx, he, ?_⟩
  rintro k rfl
  norm_num [sin_int_mul_pi] at he

-- Integer-restriction boundedness alone cannot make the range of every continuous map bounded.
example : ¬ ∀ f : ℝ → ℝ, Continuous f → IsBounded (range fun k : ℤ ↦ f k) →
    IsBounded (range f) := by
  obtain ⟨f, hc, hi, hu⟩ := exists_continuous_bounded_int_samples_unbounded_range
  exact fun h ↦ hu (h f hc hi)

-- A continuous surjection need not place values of opposite signs at a symmetric pair.
example : ¬ ∀ f : ℝ → ℝ, Continuous f → Function.Surjective f → ∃ x, f x * f (-x) < 0 := by
  obtain ⟨f, hc, hr, hn⟩ := exists_continuous_surjection_nonneg_mul_reflection
  intro h
  obtain ⟨x, hx⟩ := h f hc (range_eq_univ.mp hr)
  exact hx.not_ge (hn x)

end IntegerZeroSurjectionTest
