/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.NumberTheory.LSeries.DirichletExceptionalZero

/-! # The exceptional zero of the Dirichlet L-functions of a fixed modulus -/

open DirichletCharacter

-- The principal character has no exceptional zero: modulus one gives the zeta function.
example : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 → 1 - c / Real.log (2 + |s.im|) < s.re →
    riemannZeta s ≠ 0 := by
  obtain ⟨c, hc, h⟩ := exists_exceptional_zero_unique
  refine ⟨c, hc, fun s hs hr hz ↦ ?_⟩
  exact (h 1 1 s hs (by simpa using hr) (by rwa [LFunction_modOne_eq])).1 rfl

-- A character whose square is not principal has no zero in the region.
example : ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 ≠ 1 →
    ∀ s : ℂ, 1 - c / Real.log (q * (2 + |s.im|)) < s.re → χ.LFunction s ≠ 0 := by
  obtain ⟨c, hc, h⟩ := exists_exceptional_zero_unique
  refine ⟨c, hc, fun q _ χ hχ s hr hz ↦ hχ (h q χ s ?_ hr hz).2.1⟩
  rintro rfl
  exact LFunction_apply_one_ne_zero (by rintro rfl; simp at hχ) hz

-- Two different characters of one modulus do not both have a real zero very close to one.
example : ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ ψ : DirichletCharacter ℂ q), χ ≠ ψ →
    ∀ β γ : ℝ, β < 1 → γ < 1 → χ.LFunction β = 0 → ψ.LFunction γ = 0 →
      min β γ ≤ 1 - c / Real.log (q * 2) := by
  obtain ⟨c, hc, h⟩ := exists_exceptional_zero_unique
  refine ⟨c, hc, fun q _ χ ψ hne β γ hβ hγ hz hz' ↦ ?_⟩
  by_contra! hlt
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hlt
  exact hne ((h q ψ γ (by exact_mod_cast hγ.ne) (by simpa using h₂) hz').2.2.2.2 χ β
    (by exact_mod_cast hβ.ne) (by simpa using h₁) hz).1

#print axioms exists_exceptional_zero_unique
