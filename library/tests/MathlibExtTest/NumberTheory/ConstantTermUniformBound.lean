/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConstantTermLinearRepresentation

/-! # Tests for bounded-prefix detection of constant-term divisibility -/

open AddMonoidAlgebra MetaMathlibExt

private noncomputable def P : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := single 0 2

private theorem degree_le : laurentDeg P ≤ 0 := by
  classical
  rw [laurentDeg_le_iff]
  intro j hj i
  have h : j = 0 := by
    by_contra hne
    have hzero : P.coeff j = 0 := by simp [P, Ne.symm hne]
    exact Finsupp.mem_support_iff.mp hj hzero
  subst j
  simp

-- For the constant polynomial 2, the first hit modulo 2 is at exponent 1, not 0.
example : laurentDeg P ≤ 0 ∧ ¬ (2 : ℤ) ∣ (P ^ (0 : ℕ)).coeff 0 ∧
    (2 : ℤ) ∣ (P ^ (1 : ℕ)).coeff 0 := by
  refine ⟨degree_le, ?_, ?_⟩
  · rw [pow_zero, AddMonoidAlgebra.one_def, coeff_single, Finsupp.single_eq_same]
    decide
  · simp [P]

example : ∃ B : ℕ, ∃ n < B, (2 : ℤ) ∣ (P ^ n).coeff 0 := by
  obtain ⟨B, hB⟩ := exists_bound_constantTerm_pow_dvd (p := 2) (by decide) 1 0
  exact ⟨B, hB P degree_le ⟨1, by simp [P]⟩⟩

private def exponent : Fin 1 → ℤ := fun _ => 1

private noncomputable def trinomial : AddMonoidAlgebra ℤ (Fin 1 → ℤ) :=
  single 0 1 + single exponent 1 + single (-exponent) 1

private theorem exponent_ne_zero : exponent ≠ 0 := by
  intro h
  exact one_ne_zero (show (1 : ℤ) = 0 from congrFun h 0)

private theorem trinomial_degree_le : laurentDeg trinomial ≤ 1 := by
  classical
  rw [laurentDeg_le_iff]
  intro j hj i
  by_cases h0 : j = 0
  · subst j
    simp
  by_cases hx : j = exponent
  · subst j
    change (1 : ℤ).natAbs ≤ 1
    decide
  by_cases hnx : j = -exponent
  · subst j
    change (-1 : ℤ).natAbs ≤ 1
    decide
  have hzero : trinomial.coeff j = 0 := by
    simp [trinomial, Ne.symm h0, Ne.symm hx, Ne.symm hnx]
  exact (Finsupp.mem_support_iff.mp hj hzero).elim

-- For 1 + x + x⁻¹, the three constant monomial products in the square give 3.
private theorem trinomial_constant_terms :
    (trinomial ^ (0 : ℕ)).coeff 0 = 1 ∧ (trinomial ^ (1 : ℕ)).coeff 0 = 1 ∧
      (trinomial ^ (2 : ℕ)).coeff 0 = 3 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · simp [AddMonoidAlgebra.one_def]
  · simp [trinomial, exponent_ne_zero]
  · have hpos : exponent + exponent ≠ 0 := by
      intro h
      have h₀ : (1 : ℤ) + 1 = 0 := congrFun h 0
      omega
    have hneg : -exponent + -exponent ≠ 0 := by
      intro h
      have h₀ : (-1 : ℤ) + (-1) = 0 := congrFun h 0
      omega
    simp [trinomial, pow_two, mul_add, add_mul, exponent_ne_zero, hpos, hneg]

-- The first hit modulo 3 is at exponent 2, so the uniform bound must exceed 2.
example : ∃ B : ℕ, 2 < B ∧ ∀ Q : AddMonoidAlgebra ℤ (Fin 1 → ℤ), laurentDeg Q ≤ 1 →
    (∃ n, (3 : ℤ) ∣ (Q ^ n).coeff 0) → ∃ n < B, (3 : ℤ) ∣ (Q ^ n).coeff 0 := by
  obtain ⟨h0, h1, h2⟩ := trinomial_constant_terms
  obtain ⟨B, hB⟩ := exists_bound_constantTerm_pow_dvd (p := 3) (by decide) 1 1
  have hhit : (3 : ℤ) ∣ (trinomial ^ (2 : ℕ)).coeff 0 := by rw [h2]
  obtain ⟨n, hnB, hn⟩ := hB trinomial trinomial_degree_le ⟨2, hhit⟩
  have hn₂ : 2 ≤ n := by
    by_contra! h
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact (by decide : ¬ (3 : ℤ) ∣ 1) (h0 ▸ hn)
    · exact (by decide : ¬ (3 : ℤ) ∣ 1) (h1 ▸ hn)
  exact ⟨B, hn₂.trans_lt hnB, hB⟩
