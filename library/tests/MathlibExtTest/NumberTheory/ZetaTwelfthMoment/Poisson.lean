/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Poisson

open MetaMathlibExt.ZetaTwelfthMoment
open scoped SchwartzMap

-- When the frequency band is empty the error controls the whole shell.
example (A : 𝓢(ℝ, ℂ)) : ∃ K : ℝ, ∀ t ∈ Set.Icc (1 / 2 : ℝ) 3,
    ‖shellSum A 1 4 8 t‖ ≤ K := by
  obtain ⟨K, _, h⟩ := shellSum_error A
  refine ⟨K, fun t ht ↦ ?_⟩
  have h' := h 1 4 8 t zero_lt_one (by norm_num) (by norm_num) (by simpa using ht)
  have he : ⌊10 * (1 : ℝ) / 4 ^ 2⌋₊ = 0 := by norm_num
  have hm : modes 0 = ∅ := by ext; simp [mem_modes]
  simpa only [he, retained, hm, Finset.sum_empty, sub_zero] using h'
