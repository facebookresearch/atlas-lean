/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.PseudorandomGrassmann
import MathlibExt.Combinatorics.PseudorandomGrassmann.ShortcodeSpectrum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for Grassmann expansion

At expansion threshold one half, extract both eventual thresholds and use the actual dense
interval witness to rule out a pseudorandom counterexample. Separately check the normalization
on the smallest nonempty rank-one walk and the zero-step boundary.
-/

namespace MathlibExtTest.Combinatorics.PseudorandomGrassmann

open Module Filter Finset
open MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

local notation "𝔽₂" => ZMod 2

open Classical in
example : ∃ δ > (0 : ℝ), ∃ r p₀ : ℕ, ∀ p ≥ p₀, ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∀ S : Finset (GrVertex k p), ∀ hS : S.Nonempty, 2 * #S ≤ Fintype.card (GrVertex k p) →
      (∀ A B : Submodule 𝔽₂ (Fin k → 𝔽₂), A ≤ B → finrank 𝔽₂ A + (k - finrank 𝔽₂ B) ≤ r →
        (#(S ∩ SubGr k p A B) : ℝ) / #(SubGr k p A B) ≤ δ) → (1 / 2 : ℝ) < Φ (Gr k p) S hS := by
  obtain ⟨ε, hε, r, hp⟩ := theorem_1_12 (1 / 2 : ℝ) (by constructor <;> norm_num)
  obtain ⟨p₀, h₀⟩ := eventually_atTop.1 hp
  refine ⟨ε / 2, by positivity, r, p₀, fun p h ↦ ?_⟩
  obtain ⟨k₀, hk⟩ := eventually_atTop.1 (h₀ p h)
  refine ⟨k₀, fun k h S hS half sparse ↦ ?_⟩
  by_contra! hsmall
  obtain ⟨A, B, hab, hr, hd⟩ := hk k h S hS half hsmall
  linarith [sparse A B hab hr]

example : rankOneMultiplier 1 1 1 = -1 := by norm_num [rankOneMultiplier]

example : rankOneMultiplier 0 4 0 = 0 := by norm_num [rankOneMultiplier]

end MathlibExtTest.Combinatorics.PseudorandomGrassmann
