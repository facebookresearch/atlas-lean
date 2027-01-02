/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.CubicLine
import Mathlib.FieldTheory.Finite.GaloisField

open IntermediateField UniqueFactorizationMonoid

local notation "K" => GaloisField 2 3
local notation "ι" => algebraMap (ZMod 2) K

-- Over the two-element field, only k = 0 and a = 1 occur in the reduced search.
example {ω : K} (hω : orderOf ω = 7) :
    (∀ γ : K, adjoin (ZMod 2) {γ} = ⊤ → ∀ β : K, β ≠ 0 →
      ∃ a : ZMod 2, orderOf (β * (γ + ι a)) = 7) ↔
    ∀ d : K, (d = ω⁻¹ ∨ ∃ u : ZMod 2, d = ω + ι u) → orderOf (1 + d) = 7 := by
  have hcard : Nat.card K - 1 = 7 := by rw [GaloisField.card 2 3 (by decide)]; decide
  have h := FiniteField.cubic_line_iff_reduced_search (GaloisField.finrank 2 (n := 3) (by decide))
    (hω.trans hcard.symm)
  have hp : Nat.Prime 7 := by decide
  have hr : radical 7 = (7 : ℕ) := by simpa using radical_of_prime hp.prime
  simp only [hcard, hr] at h
  rw [h]
  constructor
  · intro ht d hd
    obtain ⟨a, ha, horder⟩ := ht 0 (by decide) (by decide) d hd
    have ha1 : a = 1 := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) a ha
    simpa [ha1] using horder
  · intro ht k hk hg d hd
    have hk0 : k = 0 := by
      by_contra hne
      exact hg.ne' (Nat.coprime_of_lt_prime hne hk hp).symm.gcd_eq_one
    exact ⟨1, one_ne_zero, by simpa [hk0] using ht d hd⟩
