/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.WidthPowers
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary.Cylinder

example : ∃ σ : ℝ, σ < 1 ∧ ∀ m : ℕ,
    ∑ k ∈ Finset.range m, (1 / (((k : ℝ) + 1) * (k + 1 + 1))) ^ σ ≤ 1 + 1 / 100 := by
  obtain ⟨σ, _, hs, h⟩ := exists_exponent (by norm_num : (0 : ℝ) < 1 / 100)
  exact ⟨σ, hs, fun m => by simpa [ratio, width, child, start] using h (start 0) m⟩
