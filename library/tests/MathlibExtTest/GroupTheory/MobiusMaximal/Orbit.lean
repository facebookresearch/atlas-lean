/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MobiusMaximal.Orbit

open MobiusMaximal

/-- A composition-closed family of strictly increasing real maps that contains all positive affine
maps, a non-affine increasing bijection and its inverse can approximate a triple with unequal gaps,
here sampled at `0`, `1` and `2`. -/
example (H : Set (ℝ → ℝ)) (f : ℝ ≃o ℝ) (hm : ∀ g ∈ H, StrictMono g)
    (hc : ∀ g ∈ H, ∀ h ∈ H, g ∘ h ∈ H) (ha : ∀ a b : ℝ, 0 < a → (fun x => a * x + b) ∈ H)
    (hf : ⇑f ∈ H) (hi : ⇑f.symm ∈ H) (hn : ¬∃ a b : ℝ, 0 < a ∧ ∀ x, f x = a * x + b) :
    ∃ g ∈ H, |g 0| < 1 / 4 ∧ |g 1 - 1| < 1 / 4 ∧ |g 2 - 8| < 1 / 4 := by
  obtain ⟨g, hg, hs⟩ := approximate_finite hm hc ha hf hi hn (fun x => x ^ 3)
    (by intro x y h; exact (show Odd (3 : ℕ) by decide).strictMono_pow h)
    {0, 1, 2} (1 / 4) (by norm_num)
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · simpa using hs 0 (by simp)
  · simpa using hs 1 (by simp)
  · have h := hs 2 (by simp)
    norm_num at h
    exact h
