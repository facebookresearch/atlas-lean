/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.LevelOneSelfTwist

/-! Tests for `MathlibExt.NumberTheory.ModularForms.LevelOneSelfTwist`. -/

open UpperHalfPlane
open scoped MatrixGroups

namespace MathlibExtTest.LevelOneSelfTwist

-- The discriminant `Δ`, with `a₁ = 1`, is not its own twist by a primitive character.
example {N : ℕ} (hN : 1 < N) {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    ∃ n : ℕ, n.Coprime N ∧ χ n ≠ 1 ∧ (qExpansion 1 CuspForm.discriminant).coeff n ≠ 0 :=
  CuspForm.exists_coprime_apply_ne_one_and_coeff_ne_zero
    (by rw [CuspForm.coe_discriminant, ModularForm.discriminant_qExpansion_coeff_one]
        exact one_ne_zero) hN hχ

-- The modulus `1` has to be excluded: its only character is `1` at every `n`.
example (χ : DirichletCharacter ℂ 1) (n : ℕ) : χ n = 1 := by
  rw [Subsingleton.elim (n : ZMod 1) 1, map_one]

-- Some twisted Hecke eigenvalue `χ(p) a_p` differs from `a_p`.
example {k : ℤ} {f : CuspForm 𝒮ℒ k} (hf : f ≠ 0)
    (hT : ∀ p : ℕ, p.Prime → ∃ c : ℂ, ModularForm.heckeT k p ⇑f = c • ⇑f) {N : ℕ} (hN : 1 < N)
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    ∃ p : ℕ, p.Prime ∧ p.Coprime N ∧
      χ p * (qExpansion 1 f).coeff p ≠ (qExpansion 1 f).coeff p := by
  obtain ⟨p, hp, hpN, hχp, hap⟩ :=
    CuspForm.exists_prime_apply_ne_one_and_coeff_ne_zero hf hT hN hχ hquad
  exact ⟨p, hp, hpN, fun h => hχp (mul_right_cancel₀ hap (h.trans (one_mul _).symm))⟩

end MathlibExtTest.LevelOneSelfTwist
