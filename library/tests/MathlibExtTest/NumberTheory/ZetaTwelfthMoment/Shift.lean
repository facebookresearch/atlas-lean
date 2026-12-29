/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Shift
import Mathlib.Tactic.Linarith

open MetaMathlibExt.ZetaTwelfthMoment Set
open scoped SchwartzMap

-- For equal heights every nonzero displacement is in the separated range.
example (A : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, ∀ X G t n : ℝ, 1 ≤ X → G / X ∈ Icc (0 : ℝ) 2 → 0 < t → n ≠ 0 →
      ‖correlation A X G t t n‖ ≤ C * X / (t * |n|) := by
  obtain ⟨C, _, h⟩ := correlation_bounds A
  refine ⟨C, fun X G t n hX hg ht hn ↦ ?_⟩
  apply (h t X G t t n ht (by linarith) hX hg).2.2.2 hn
  simpa using (abs_pos.mpr hn)
