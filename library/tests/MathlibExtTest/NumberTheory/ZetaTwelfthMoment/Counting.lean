/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Counting

open MetaMathlibExt.ZetaTwelfthMoment

-- A single large center also forces the sixth-power restriction.
example : ∃ A B C : ℝ, ∀ T G t : ℝ, 1 ≤ T → B * logScale T ^ 2 ≤ G → G ≤ T →
    t ∈ Set.Icc (T / 2) (3 * T) → A * logScale T < energy T G t →
    G ^ 6 ≤ C * T ^ 2 * logScale T ^ 4 := by
  obtain ⟨A, B, C, _, _, _, h⟩ := large_count
  refine ⟨A, B, C, fun T G t hT hg hG ht he ↦ ?_⟩
  simpa using h T G t {0} hT hg hG (by simp) (by simpa [height] using ht)
    (by simpa [height] using he)
