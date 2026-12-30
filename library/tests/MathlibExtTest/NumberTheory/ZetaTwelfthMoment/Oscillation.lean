/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Oscillation

open MetaMathlibExt.ZetaTwelfthMoment
open scoped FourierTransform SchwartzMap

-- Include equality at the frequency threshold, with a negative frequency.
example (A : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ^ 2 * ‖𝓕 (shell A zero_lt_one 2 0 t) (-t)‖ ≤ C := by
  obtain ⟨C, _, h⟩ := shell_decay A
  refine ⟨C, fun t ht ↦ ?_⟩
  have he := (h 1 zero_lt_one 2 0 t le_rfl (by simp) (by simp)).2
    (-t) (neg_ne_zero.mpr ht.ne') (by simp)
  simpa using he
