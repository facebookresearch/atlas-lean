/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinLambdaTildeSqCongr

/-!
# The Eisenstein division congruence at norm seven

For `λ = 1 + 3ρ`, reduction sends `ρ` to `2` in `ZMod 7`. The exponents in the
congruence are `4` and `5`.
-/

namespace MathlibExtTest.NumberTheory.EisensteinDivision

open MetaMathlibExt

private noncomputable def ρ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private noncomputable def χ (t : ZMod 7) : ℂ :=
  if t ^ 2 = 1 then 1 else if t ^ 2 = 2 then ρ else ρ ^ 2

example (L : PeriodPair) (p : ℝ)
    (hp : p = ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(2 / 3) : ℝ))
    (h₁ : L.ω₁ = p) (h₂ : L.ω₂ = p * ρ) :
    let f (r : ℕ) := 6 * L.weierstrassP (p * (r / (1 + 3 * ρ))) /
      (9 + L.derivWeierstrassP (p * (r / (1 + 3 * ρ))))
    ∃ x : ℂ, IsIntegral ℤ x ∧ x ∈ IntermediateField.adjoin ℚ ({ρ, f 1} : Set ℂ) ∧
      (∏ r ∈ (Finset.Ioo 0 7).filter (fun r : ℕ => χ r = 1), f r) ^ 2 - f 1 ^ 4 = f 1 ^ 5 * x := by
  have hχ (t : ZMod 7) (ht : t ≠ 0) : ∃ j : ℕ, χ t = ρ ^ j ∧ t ^ 2 = 2 ^ j := by
    by_cases h : t ^ 2 = 1
    · exact ⟨0, by simp [χ, h]⟩
    by_cases h' : t ^ 2 = 2
    · exact ⟨1, by rw [χ, ite_eq_right h, ite_eq_left h', pow_one], by rw [pow_one, h']⟩
    have hs : ∀ s : ZMod 7, s = 0 ∨ s ^ 2 = 1 ∨ s ^ 2 = 2 ∨ s ^ 2 = 2 ^ 2 := by decide
    exact ⟨2, by simp [χ, h, h'], (((hs t).resolve_left ht).resolve_left h).resolve_left h'⟩
  have h := eisensteinLambdaTilde_sq_congr L p hp h₁ h₂ 1 3 rfl rfl 7 (by decide)
    (by norm_num) 2 (by decide) χ hχ
  simpa only [ρ, Int.cast_one, Int.cast_ofNat, Nat.cast_one] using h

end MathlibExtTest.NumberTheory.EisensteinDivision
