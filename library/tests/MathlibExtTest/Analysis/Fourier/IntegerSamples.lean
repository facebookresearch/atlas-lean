/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.IntegerSamples

open scoped FourierTransform SchwartzMap

-- If distinct integer translates are disjoint, only the unshifted integral remains.
example (f : 𝓢(ℝ, ℂ)) (hf : ∀ x : ℝ, f x ≠ 0 → 0 < x ∧ x < 1) (s : Finset ℤ) :
    ∑ m ∈ s, ‖𝓕 f m‖ ^ 2 ≤ (∫ x : ℝ, f x * star (f x)).re := by
  suffices ∀ n : ℤ, n ∉ ({0} : Finset ℤ) → ∀ x : ℝ, f x = 0 ∨ f (x - n) = 0 by
    simpa using f.sum_norm_sq_fourier_le s {0} this
  intro n hn x
  simp only [Finset.mem_singleton] at hn
  by_contra! h
  obtain ⟨hx, hx'⟩ := hf x h.1
  obtain ⟨hy, hy'⟩ := hf _ h.2
  rcases lt_or_gt_of_ne hn with hl | hr
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
