/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IncompleteExponentialSumExistsTrigPolyMinorantMajorant

/-!
# Tests for trigonometric bounds on a closed arc

The arc from `1/5` to `3/5` tests the coefficients and the bounds at a translated interior
point, a translated endpoint, and an exterior point.
-/

namespace MathlibExtTest.NumberTheory.IncompleteExponentialSumExistsTrigPolyMinorantMajorant

open Complex Finset

example :
    ∃ cm cp : ℤ → ℂ, cm 0 = (1 / 5 : ℂ) ∧ cp 0 = (3 / 5 : ℂ) ∧
      let S (c : ℤ → ℂ) (x : ℝ) :=
        ∑ k ∈ Icc (-4 : ℤ) 4, c k * exp (2 * Real.pi * I * k * x)
      (S cm (7 / 5)).im = 0 ∧ (S cp (7 / 5)).im = 0 ∧
      (S cm (7 / 5)).re ≤ 1 ∧ 1 ≤ (S cp (7 / 5)).re ∧
      (S cm (8 / 5)).re ≤ 1 ∧ 1 ≤ (S cp (8 / 5)).re ∧
      (S cm (4 / 5)).re ≤ 0 ∧ 0 ≤ (S cp (4 / 5)).re := by
  obtain ⟨cm, cp, hm, hp, h⟩ :=
    MetaMathlibExt.exists_trigPoly_minorant_majorant (1 / 5) (3 / 5)
      (by norm_num) (by norm_num) 4 (by decide)
  let arc := {y : ℝ | ∃ n : ℤ, 1 / 5 ≤ y - n ∧ y - n ≤ 3 / 5}
  have h₁ : (7 / 5 : ℝ) ∈ arc := ⟨1, by norm_num, by norm_num⟩
  have h₂ : (8 / 5 : ℝ) ∈ arc := ⟨1, by norm_num, by norm_num⟩
  have h₃ : (4 / 5 : ℝ) ∉ arc := by
    rintro ⟨n, hn₁, hn₂⟩
    have hlt : (n : ℝ) < 1 := by linarith
    have hgt : (0 : ℝ) < (n : ℝ) := by linarith
    have hlt' : n < 1 := by exact_mod_cast hlt
    have hgt' : 0 < n := by exact_mod_cast hgt
    omega
  have hi := h (7 / 5)
  have he := h (8 / 5)
  have ho := h (4 / 5)
  dsimp only at hi he ho
  rw [Set.indicator_of_mem h₁] at hi
  rw [Set.indicator_of_mem h₂] at he
  rw [Set.indicator_of_notMem h₃] at ho
  refine ⟨cm, cp, ?_, ?_, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, he.2.2.1, he.2.2.2,
    ho.2.2.1, ho.2.2.2⟩
  · norm_num at hm ⊢
    simpa using hm
  · norm_num at hp ⊢
    simpa using hp

end MathlibExtTest.NumberTheory.IncompleteExponentialSumExistsTrigPolyMinorantMajorant
