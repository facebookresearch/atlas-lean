/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.MConvexSupportDerivatives
import Mathlib.Tactic.FinCases

/-!
# Tests for `MConvexSupportDerivatives`

Exercise `zero_mem_M_and_pderiv_mem_M` across the zero polynomial edge case, degree-`1`
differentiation (including differentiating away an unused variable), degree-`2` mixed monomials,
and a degree-`3` polynomial with multi-point M-convex support.
-/

namespace MathlibExtTest.Combinatorics.MConvexSupportDerivatives

open Finsupp MvPolynomial
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

-- 1. Zero polynomial lies in `M n d` for arbitrary `n` and `d`.
example (n d : ℕ) : (⟨0, isHomogeneous_zero (Fin n) ℝ d⟩ : H n d) ∈ M n d :=
  (zero_mem_M_and_pderiv_mem_M n d).1

-- 2. Degree `1 -> 0` and differentiating away an unused coordinate gives `0 ∈ M 3 0`.
example :
    let f : H 3 1 :=
      ⟨X 0 + C 2 * X 1, (isHomogeneous_X ℝ 0).add ((isHomogeneous_X ℝ 1).C_mul 2)⟩
    (⟨f.1.pderiv 0, f.2.pderiv⟩ ∈ M 3 0) ∧
      (⟨f.1.pderiv 2, f.2.pderiv⟩ = (⟨0, isHomogeneous_zero (Fin 3) ℝ 0⟩ : H 3 0) ∧
        ⟨f.1.pderiv 2, f.2.pderiv⟩ ∈ M 3 0) := by
  classical
  let f : H 3 1 :=
    ⟨X 0 + C 2 * X 1, (isHomogeneous_X ℝ 0).add ((isHomogeneous_X ℝ 1).C_mul 2)⟩
  have h01 : single (0 : Fin 3) 1 ≠ single 1 1 := fun h => by
    simpa using congrArg (fun v : Fin 3 →₀ ℕ => v 0) h
  have hf_supp :
      ∀ α ∈ (f.1.support : Set (Fin 3 →₀ ℕ)), α = single 0 1 ∨ α = single 1 1 := by
    intro α hα
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff] at hα
    change (X 0 + C 2 * X 1 : MvPolynomial (Fin 3) ℝ).coeff α ≠ 0 at hα
    by_contra h
    rw [not_or] at h
    exact hα (by
      simp [AddMonoidAlgebra.coeff_add, coeff_C_mul, coeff_X,
        Ne.symm h.1, Ne.symm h.2])
  have h0_mem : single 0 1 ∈ (f.1.support : Set (Fin 3 →₀ ℕ)) := by
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    change (X 0 + C 2 * X 1 : MvPolynomial (Fin 3) ℝ).coeff (single 0 1) ≠ 0
    simp [AddMonoidAlgebra.coeff_add, coeff_C_mul, coeff_X, h01.symm]
  have h1_mem : single 1 1 ∈ (f.1.support : Set (Fin 3 →₀ ℕ)) := by
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    change (X 0 + C 2 * X 1 : MvPolynomial (Fin 3) ℝ).coeff (single 1 1) ≠ 0
    simp [AddMonoidAlgebra.coeff_add, coeff_C_mul, coeff_X, h01]
  have hfM : f ∈ M 3 1 := by
    refine ⟨fun α hα β hβ i hi => ?_, fun m => ?_⟩
    · rcases hf_supp α hα with rfl | rfl <;> rcases hf_supp β hβ with rfl | rfl
      · simp at hi
      · have hi0 : i = 0 := by by_contra h; simp [h] at hi
        subst hi0
        exact ⟨1, by simp, by simpa using h1_mem⟩
      · have hi1 : i = 1 := by by_contra h; simp [h] at hi
        subst hi1
        exact ⟨0, by simp, by simpa using h0_mem⟩
      · simp at hi
    · show 0 ≤ f.1.coeff m
      change 0 ≤ (X 0 + C 2 * X 1 : MvPolynomial (Fin 3) ℝ).coeff m
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        coeff_C_mul, coeff_X]
      split_ifs <;> norm_num
  have hp0 := (zero_mem_M_and_pderiv_mem_M 3 0).2 0 f hfM
  have hp2 := (zero_mem_M_and_pderiv_mem_M 3 0).2 2 f hfM
  have hz :
      (⟨f.1.pderiv 2, f.2.pderiv⟩ : H 3 0) = ⟨0, isHomogeneous_zero (Fin 3) ℝ 0⟩ := by
    ext1
    simp [f, pderiv_X]
  exact ⟨hp0, hz, hp2⟩

-- 3. Degree `2 -> 1` mixed monomial `X 0 * X 1` (plus unused coordinate `X 2`).
example :
    let f : H 3 2 := ⟨X 0 * X 1, (isHomogeneous_X ℝ 0).mul (isHomogeneous_X ℝ 1)⟩
    ⟨f.1.pderiv 0, f.2.pderiv⟩ ∈ M 3 1 ∧ ⟨f.1.pderiv 2, f.2.pderiv⟩ ∈ M 3 1 := by
  classical
  let f : H 3 2 := ⟨X 0 * X 1, (isHomogeneous_X ℝ 0).mul (isHomogeneous_X ℝ 1)⟩
  have hfM : f ∈ M 3 2 := by
    refine ⟨fun α hα β hβ i hi => ?_, fun m => ?_⟩
    · rw [Finset.mem_coe, MvPolynomial.mem_support_iff] at hα hβ
      have ha : α = single 0 1 + single 1 1 := by
        by_contra h
        exact hα (by simp [f, X, monomial_mul_monomial, coeff_monomial, Ne.symm h])
      have hb : β = single 0 1 + single 1 1 := by
        by_contra h
        exact hβ (by simp [f, X, monomial_mul_monomial, coeff_monomial, Ne.symm h])
      subst ha hb
      simp at hi
    · show 0 ≤ f.1.coeff m
      simp only [f, X, monomial_mul_monomial, one_mul, coeff_monomial]
      split_ifs <;> norm_num
  exact ⟨(zero_mem_M_and_pderiv_mem_M 3 1).2 0 f hfM,
    (zero_mem_M_and_pderiv_mem_M 3 1).2 2 f hfM⟩

-- 4. Degree `3 -> 2` multi-term polynomial `X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2`.
example :
    let f : H 2 3 :=
      ⟨X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2,
        ((isHomogeneous_X_pow 0 2).mul (isHomogeneous_X ℝ 1)).add
          ((isHomogeneous_X ℝ 0).mul (isHomogeneous_X_pow 1 2))⟩
    ⟨f.1.pderiv 0, f.2.pderiv⟩ ∈ M 2 2 ∧ (f.1.pderiv 0).coeff (single 1 2) = 1 := by
  classical
  let m₁ : Fin 2 →₀ ℕ := single 0 2 + single 1 1
  let m₂ : Fin 2 →₀ ℕ := single 0 1 + single 1 2
  have hf_eq : (X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) =
      monomial m₁ 1 + monomial m₂ 1 := by
    simp [m₁, m₂, X, monomial_pow, monomial_mul_monomial]
  let f : H 2 3 :=
    ⟨X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2,
      ((isHomogeneous_X_pow 0 2).mul (isHomogeneous_X ℝ 1)).add
        ((isHomogeneous_X ℝ 0).mul (isHomogeneous_X_pow 1 2))⟩
  have hm₁_mem : m₁ ∈ (f.1.support : Set (Fin 2 →₀ ℕ)) := by
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    change (X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).coeff m₁ ≠ 0
    rw [hf_eq]
    norm_num [m₁, m₂, coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two]
  have hm₂_mem : m₂ ∈ (f.1.support : Set (Fin 2 →₀ ℕ)) := by
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    change (X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).coeff m₂ ≠ 0
    rw [hf_eq]
    norm_num [m₁, m₂, coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two]
  have hsupp : ∀ α ∈ (f.1.support : Set (Fin 2 →₀ ℕ)), α = m₁ ∨ α = m₂ := by
    intro α hα
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff] at hα
    change (X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).coeff α ≠ 0 at hα
    rw [hf_eq] at hα
    by_contra h
    rw [not_or] at h
    exact hα (by simp [coeff_monomial, Ne.symm h.1, Ne.symm h.2])
  have hfM : f ∈ M 2 3 := by
    refine ⟨fun α hα β hβ i hi => ?_, fun m => ?_⟩
    · rcases hsupp α hα with rfl | rfl <;> rcases hsupp β hβ with rfl | rfl
      · simp at hi
      · have hi0 : i = 0 := by fin_cases i <;> simp_all [m₁, m₂]
        subst hi0
        have hexch : m₁ - single 0 1 + single 1 1 = m₂ := by
          ext k; fin_cases k <;> simp [m₁, m₂]
        exact ⟨1, by simp [m₁, m₂], by rwa [hexch]⟩
      · have hi1 : i = 1 := by fin_cases i <;> simp_all [m₁, m₂]
        subst hi1
        have hexch : m₂ - single 1 1 + single 0 1 = m₁ := by
          ext k; fin_cases k <;> simp [m₁, m₂]
        exact ⟨0, by simp [m₁, m₂], by rwa [hexch]⟩
      · simp at hi
    · show 0 ≤ f.1.coeff m
      change 0 ≤ (X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).coeff m
      rw [hf_eq]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_monomial]
      split_ifs <;> norm_num
  have hp := (zero_mem_M_and_pderiv_mem_M 2 2).2 0 f hfM
  refine ⟨hp, ?_⟩
  change ((X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).pderiv 0).coeff
    (single 1 2) = 1
  rw [hf_eq, coeff_pderiv, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    coeff_monomial, coeff_monomial]
  have hne1 : single (1 : Fin 2) 2 + single (0 : Fin 2) 1 ≠ m₁ := by
    intro h
    have := congrArg (fun v : Fin 2 →₀ ℕ => v 0) h
    simp [m₁] at this
  have heq2 : single (1 : Fin 2) 2 + single (0 : Fin 2) 1 = m₂ := by
    ext k; fin_cases k <;> simp [m₂]
  simp [hne1.symm, heq2.symm]

end MathlibExtTest.Combinatorics.MConvexSupportDerivatives
