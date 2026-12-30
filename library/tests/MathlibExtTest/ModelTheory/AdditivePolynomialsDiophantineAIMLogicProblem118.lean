/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.Coeff
import MathlibExt.ModelTheory.AdditivePolynomialsDiophantineAIMLogicProblem118

/-!
# Tests for the Diophantine definition of additive polynomials

Over `𝔽₂[X]`, one system of equations accepts `X² + X` and rejects `X³`.
-/

namespace MathlibExtTest.ModelTheory.AdditivePolynomialsDiophantineAIMLogicProblem118

open MathlibExt.ModelTheory.AdditivePolynomialsDiophantineAIMLogicProblem118Wanted
open MetaMathlibExt Polynomial

example : ∃ (n : ℕ) (S : Finset (MvPolynomial (Fin 1 ⊕ Fin n) (ZMod 2)[X])),
    (∃ y : Fin n → (ZMod 2)[X], ∀ q ∈ S,
      MvPolynomial.eval₂ (RingHom.id _) (Sum.elim (fun _ => X ^ 2 + X) y) q = 0) ∧
    ¬ (∃ y : Fin n → (ZMod 2)[X], ∀ q ∈ S,
      MvPolynomial.eval₂ (RingHom.id _) (Sum.elim (fun _ => X ^ 3) y) q = 0) := by
  obtain ⟨n, S, hS⟩ := additivePolynomialsDiophantine_holds 2 Nat.prime_two
  refine ⟨n, S, (hS (fun _ => X ^ 2 + X)).mp ?_, fun hy => ?_⟩
  · intro k hk
    by_cases h₂ : k = 2
    · exact ⟨1, by simp [h₂]⟩
    by_cases h₁ : k = 1
    · exact ⟨0, by simp [h₁]⟩
    have hne := mem_support_iff.mp hk
    exact (hne (by simp [coeff_X_pow, coeff_X, h₂, Ne.symm h₁])).elim
  · have h := (hS (fun _ => X ^ 3)).mpr hy
    have h₃ : 3 ∈ (X ^ 3 : (ZMod 2)[X]).support := by
      apply mem_support_iff.mpr
      rw [coeff_X_pow_self]
      decide
    obtain ⟨i, hi⟩ := h 3 h₃
    have hib : i < 2 := by
      by_contra! hge
      have hle : (2 : ℕ) ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
      omega
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl <;> omega

example : IsDiophantineSet (RingHom.id (ZMod 3)[X]) (additivePolynomials 3) :=
  additivePolynomialsDiophantine_holds 3 Nat.prime_three

end MathlibExtTest.ModelTheory.AdditivePolynomialsDiophantineAIMLogicProblem118
