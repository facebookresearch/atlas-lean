/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem921
import Mathlib.Tactic.NormNum

/-! # The square-root threshold for four-chromatic graphs -/

open Filter MathlibExt.Combinatorics.ErdosProblem921Wanted

example : ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
    G.chromaticNumber = 4 ∧ ∀ l ∈ G.oddCycleLengths, a * Real.sqrt n < l := by
  obtain ⟨a, _, ha, _, h, _⟩ := conjecture_holds 4 le_rfl
  have he : (4 : ℝ) - 2 = 2 := by norm_num
  exact ⟨a, ha, by simpa only [he, ← Real.sqrt_eq_rpow, Nat.cast_ofNat] using h⟩

example : ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    G.chromaticNumber = 4 → ∃ l ∈ G.oddCycleLengths, (l : ℝ) ≤ b * Real.sqrt n := by
  obtain ⟨_, b, _, hb, _, h⟩ := conjecture_holds 4 le_rfl
  have he : (4 : ℝ) - 2 = 2 := by norm_num
  exact ⟨b, hb, by simpa only [he, ← Real.sqrt_eq_rpow, Nat.cast_ofNat] using h⟩
