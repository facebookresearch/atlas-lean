/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LorentzianIdentificationMConvex
import Mathlib.Tactic

/-!
# Tests for `identification_mem_M`

Exercises `MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials.`
`identification_mem_M` on:
- The uniform matroid `U_{2,3}` basis polynomial `w₀ w₁ + w₀ w₂ + w₁ w₂ ∈ M 3 2`
  (identifying `w₂` with `w₀` yields `w₀² + 2 w₀ w₁ ∈ M 2 2`).
- The uniform matroid `U_{3,4}` basis polynomial `e₃`
  (identifying `w₃` with `w₀` yields `w₀² w₁ + w₀² w₂ + 2 w₀ w₁ w₂`).
- Edge cases: zero polynomial and degree `0`.
- Hypothesis-sharpness checks: dropping M-convexity (`w₀² + w₂²`) and dropping nonnegativity
  (`w₀ w₁ - 2 w₀ w₂`, whose identification has a negative coefficient).
-/

open Finsupp MvPolynomial
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

namespace MathlibExtTest.Combinatorics.LorentzianIdentificationMConvexTests

private lemma elem2_mem_M :
    let p : MvPolynomial (Fin 3) ℝ := X 0 * X 1 + X 0 * X 2 + X 1 * X 2
    have hp : p.IsHomogeneous 2 := by
      refine (((isHomogeneous_X ℝ (0 : Fin 3)).mul (isHomogeneous_X ℝ 1)).add
        ((isHomogeneous_X ℝ 0).mul (isHomogeneous_X ℝ 2))).add
        ((isHomogeneous_X ℝ 1).mul (isHomogeneous_X ℝ 2))
    (⟨p, hp⟩ : H 3 2) ∈ M 3 2 := by
  intro p hp
  let a01 : Fin 3 →₀ ℕ := single 0 1 + single 1 1
  let a02 : Fin 3 →₀ ℕ := single 0 1 + single 2 1
  let a12 : Fin 3 →₀ ℕ := single 1 1 + single 2 1
  have hp_eq : p = monomial a01 1 + monomial a02 1 + monomial a12 1 := by
    simp [p, a01, a02, a12, monomial_eq, Fin.prod_univ_three]
  have hne01_02 : a01 ≠ a02 := fun h => by
    have := DFunLike.congr_fun h 1; simp [a01, a02] at this
  have hne01_12 : a01 ≠ a12 := fun h => by
    have := DFunLike.congr_fun h 0; simp [a01, a12] at this
  have hne02_12 : a02 ≠ a12 := fun h => by
    have := DFunLike.congr_fun h 0; simp [a02, a12] at this
  have hcoeff : ∀ m : Fin 3 →₀ ℕ,
      p.coeff m = if m = a01 ∨ m = a02 ∨ m = a12 then 1 else 0 := by
    intro m
    rw [hp_eq]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial]
    by_cases h1 : m = a01
    · subst h1; simp [hne01_02.symm, hne01_12.symm]
    · by_cases h2 : m = a02
      · subst h2; simp [h1, hne01_02, hne02_12.symm]
      · by_cases h3 : m = a12
        · subst h3; simp [h1, h2, hne01_12, hne02_12]
        · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  have hnn : ∀ m : Fin 3 →₀ ℕ, 0 ≤ p.coeff m := fun m => by
    rw [hcoeff]; split_ifs <;> norm_num
  have hsupp : (p.support : Set (Fin 3 →₀ ℕ)) = {a01, a02, a12} := by
    ext m
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff, hcoeff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs with h
    · simpa using h
    · simpa using h
  refine ⟨?_, hnn⟩
  change MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex (p.support : Set (Fin 3 →₀ ℕ))
  rw [hsupp]
  rintro α (rfl | rfl | rfl) β (rfl | rfl | rfl) k hk
  · omega
  · have hk1 : k = 1 := by fin_cases k <;> simp [a01, a02] at hk ⊢
    subst hk1
    refine ⟨2, by simp [a01, a02], Or.inr (Or.inl ?_)⟩
    ext j; fin_cases j <;> simp [a01, a02]
  · have hk0 : k = 0 := by fin_cases k <;> simp [a01, a12] at hk ⊢
    subst hk0
    refine ⟨2, by simp [a01, a12], Or.inr (Or.inr ?_)⟩
    ext j; fin_cases j <;> simp [a01, a12]
  · have hk2 : k = 2 := by fin_cases k <;> simp [a01, a02] at hk ⊢
    subst hk2
    refine ⟨1, by simp [a01, a02], Or.inl ?_⟩
    ext j; fin_cases j <;> simp [a01, a02]
  · omega
  · have hk0 : k = 0 := by fin_cases k <;> simp [a02, a12] at hk ⊢
    subst hk0
    refine ⟨1, by simp [a02, a12], Or.inr (Or.inr ?_)⟩
    ext j; fin_cases j <;> simp [a02, a12]
  · have hk2 : k = 2 := by fin_cases k <;> simp [a01, a12] at hk ⊢
    subst hk2
    refine ⟨0, by simp [a01, a12], Or.inl ?_⟩
    ext j; fin_cases j <;> simp [a01, a12]
  · have hk1 : k = 1 := by fin_cases k <;> simp [a02, a12] at hk ⊢
    subst hk1
    refine ⟨0, by simp [a02, a12], Or.inr (Or.inl ?_)⟩
    ext j; fin_cases j <;> simp [a02, a12]
  · omega

/-- Concrete test on `U_{2,3}`: identifying `w₂` with `w₀` yields `w₀² + 2 w₀ w₁`. -/
example :
    let p : MvPolynomial (Fin 3) ℝ := X 0 * X 1 + X 0 * X 2 + X 1 * X 2
    let hp : p.IsHomogeneous 2 :=
      (((isHomogeneous_X ℝ (0 : Fin 3)).mul (isHomogeneous_X ℝ 1)).add
        ((isHomogeneous_X ℝ 0).mul (isHomogeneous_X ℝ 2))).add
        ((isHomogeneous_X ℝ 1).mul (isHomogeneous_X ℝ 2))
    let q := rename (Fin.lastCases (0 : Fin 2) id) p
    (⟨q, hp.rename_isHomogeneous⟩ : H 2 2) ∈ M 2 2 ∧
      q.coeff (single 0 2) = 1 ∧ q.coeff (single 0 1 + single 1 1) = 2 := by
  intro p hp q
  have hq : q = X 0 ^ 2 + C (2 : ℝ) * (X 0 * X 1) := by
    have h0 : Fin.lastCases (0 : Fin 2) id (0 : Fin 3) = (0 : Fin 2) := by
      rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, Fin.lastCases_castSucc]; rfl
    have h1 : Fin.lastCases (0 : Fin 2) id (1 : Fin 3) = (1 : Fin 2) := by
      rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, Fin.lastCases_castSucc]; rfl
    have h2 : Fin.lastCases (0 : Fin 2) id (2 : Fin 3) = (0 : Fin 2) := by
      rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.lastCases_last]
    simp only [q, p, map_add, map_mul, rename_X, h0, h1, h2, map_ofNat]
    ring
  have h1m : (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) = monomial (single 0 2) 1 := by
    simp [monomial_eq]
  have h2m : (C (2 : ℝ) * (X 0 * X 1) : MvPolynomial (Fin 2) ℝ) =
      monomial (single 0 1 + single 1 1) 2 := by
    simp [monomial_eq, Fin.prod_univ_two]
  refine ⟨identification_mem_M (0 : Fin 2) ⟨p, hp⟩ elem2_mem_M, ?_, ?_⟩
  · rw [hq, h1m, h2m, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_monomial, coeff_monomial]
    have hne : single (0 : Fin 2) 1 + single 1 1 ≠ single 0 2 := fun h => by
      have := DFunLike.congr_fun h 1; simp at this
    simp [hne]
  · rw [hq, h1m, h2m, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_monomial, coeff_monomial]
    have hne : single (0 : Fin 2) 2 ≠ single 0 1 + single 1 1 := fun h => by
      have := DFunLike.congr_fun h 1; simp at this
    simp [hne]

/-- Concrete test on `U_{3,4}`: identifying `w₃` with `w₀` merges two terms into
`2 w₀ w₁ w₂`. -/
example :
    let p : MvPolynomial (Fin 4) ℝ :=
      X 0 * X 1 * X 2 + X 0 * X 1 * X 3 + X 0 * X 2 * X 3 + X 1 * X 2 * X 3
    let q := rename (Fin.lastCases (0 : Fin 3) id) p
    q = X 0 ^ 2 * X 1 + X 0 ^ 2 * X 2 + C (2 : ℝ) * (X 0 * X 1 * X 2) := by
  intro p q
  have h0 : Fin.lastCases (0 : Fin 3) id (0 : Fin 4) = (0 : Fin 3) := by
    rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl, Fin.lastCases_castSucc]; rfl
  have h1 : Fin.lastCases (0 : Fin 3) id (1 : Fin 4) = (1 : Fin 3) := by
    rw [show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl, Fin.lastCases_castSucc]; rfl
  have h2 : Fin.lastCases (0 : Fin 3) id (2 : Fin 4) = (2 : Fin 3) := by
    rw [show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl, Fin.lastCases_castSucc]; rfl
  have h3 : Fin.lastCases (0 : Fin 3) id (3 : Fin 4) = (0 : Fin 3) := by
    rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.lastCases_last]
  simp only [q, p, map_add, map_mul, rename_X, h0, h1, h2, h3, map_ofNat]
  ring

/-- Edge case: the zero polynomial maps to `0 ∈ M n d`. -/
example (n d : ℕ) (i : Fin n) :
    (⟨rename (Fin.lastCases i id) (0 : MvPolynomial (Fin (n + 1)) ℝ),
      (isHomogeneous_zero _ _ d).rename_isHomogeneous⟩ : H n d) ∈ M n d :=
  identification_mem_M i ⟨0, isHomogeneous_zero _ _ d⟩
    ⟨by intro α hα; simp at hα, by simp⟩

/-- Edge case: degree `0` constant polynomial `5`. -/
example :
    let g : H 2 0 := ⟨C (5 : ℝ), isHomogeneous_C _ 5⟩
    (⟨rename (Fin.lastCases (0 : Fin 1) id) g.1,
      g.2.rename_isHomogeneous⟩ : H 1 0) ∈ M 1 0 := by
  intro g
  refine identification_mem_M (0 : Fin 1) g ⟨?_, ?_⟩
  · rintro α hα β hβ k hk
    have ha : α = 0 := by
      rw [Finset.mem_coe, MvPolynomial.mem_support_iff, coeff_C] at hα
      by_contra hne; simp [Ne.symm hne] at hα
    have hb : β = 0 := by
      rw [Finset.mem_coe, MvPolynomial.mem_support_iff, coeff_C] at hβ
      by_contra hne; simp [Ne.symm hne] at hβ
    subst ha; subst hb; simp at hk
  · intro m; rw [coeff_C]; split_ifs <;> norm_num

/-- Sharpness of M-convexity: `w₀² + w₂²` has nonnegative coefficients, but identifying `w₂`
with `w₁` produces `w₀² + w₁²`, which is NOT in `M 2 2`. -/
example :
    let p : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 + X 2 ^ 2
    let q := rename (Fin.lastCases (1 : Fin 2) id) p
    ¬ MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex
      (q.support : Set (Fin 2 →₀ ℕ)) := by
  intro p q hM
  have h0f : Fin.lastCases (1 : Fin 2) id (0 : Fin 3) = (0 : Fin 2) := by
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, Fin.lastCases_castSucc]; rfl
  have h2f : Fin.lastCases (1 : Fin 2) id (2 : Fin 3) = (1 : Fin 2) := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.lastCases_last]
  have hq : q = monomial (single 0 2) 1 + monomial (single 1 2) 1 := by
    simp only [q, p, map_add, map_pow, rename_X, h0f, h2f]
    simp [monomial_eq]
  have hne : single (0 : Fin 2) 2 ≠ single 1 2 := fun h => by
    have := DFunLike.congr_fun h 0; simp at this
  have h0 : single (0 : Fin 2) 2 ∈ (q.support : Set (Fin 2 →₀ ℕ)) := by
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff, hq, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_monomial, coeff_monomial]
    simp [hne.symm]
  have h1 : single (1 : Fin 2) 2 ∈ (q.support : Set (Fin 2 →₀ ℕ)) := by
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff, hq, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_monomial, coeff_monomial]
    simp [hne]
  obtain ⟨j, hj_lt, hmem⟩ := hM _ h0 _ h1 0 (by simp)
  have hj1 : j = 1 := by fin_cases j <;> simp at hj_lt ⊢
  subst hj1
  rw [Finset.mem_coe, MvPolynomial.mem_support_iff, hq, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, coeff_monomial, coeff_monomial] at hmem
  have hne1 : single (0 : Fin 2) 2 ≠ single 0 2 - single 0 1 + single 1 1 := fun h => by
    have := DFunLike.congr_fun h 1; simp at this
  have hne2 : single (1 : Fin 2) 2 ≠ single 0 2 - single 0 1 + single 1 1 := fun h => by
    have := DFunLike.congr_fun h 0; simp at this
  simp [hne1, hne2] at hmem

/-- Sharpness of nonnegativity: `w₀ w₁ - 2 w₀ w₂` has M-convex support, yet identifying
`w₂` with `w₁` produces `-w₀ w₁`, which has a negative coefficient and is NOT in `M 2 2`. -/
example :
    let p : MvPolynomial (Fin 3) ℝ := X 0 * X 1 - C (2 : ℝ) * (X 0 * X 2)
    let hp : p.IsHomogeneous 2 :=
      ((isHomogeneous_X ℝ (0 : Fin 3)).mul (isHomogeneous_X ℝ 1)).sub
        (((isHomogeneous_X ℝ 0).mul (isHomogeneous_X ℝ 2)).C_mul 2)
    let q := rename (Fin.lastCases (1 : Fin 2) id) p
    (⟨q, hp.rename_isHomogeneous⟩ : H 2 2) ∉ M 2 2 := by
  intro p hp q hmem
  have h0f : Fin.lastCases (1 : Fin 2) id (0 : Fin 3) = (0 : Fin 2) := by
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, Fin.lastCases_castSucc]; rfl
  have h1f : Fin.lastCases (1 : Fin 2) id (1 : Fin 3) = (1 : Fin 2) := by
    rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, Fin.lastCases_castSucc]; rfl
  have h2f : Fin.lastCases (1 : Fin 2) id (2 : Fin 3) = (1 : Fin 2) := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.lastCases_last]
  have hq : q = monomial (single 0 1 + single 1 1) (-1 : ℝ) := by
    have h1 : q = -(X 0 * X 1) := by
      simp only [q, p, map_sub, map_mul, rename_X, h0f, h1f, h2f, map_ofNat]
      ring
    rw [h1, show -(X 0 * X 1 : MvPolynomial (Fin 2) ℝ) = C (-1 : ℝ) * (X 0 * X 1) by simp]
    simp [monomial_eq, Fin.prod_univ_two]
  have hnn := hmem.2 (single 0 1 + single 1 1)
  change 0 ≤ q.coeff (single 0 1 + single 1 1) at hnn
  rw [hq, coeff_monomial, ite_eq_left rfl] at hnn
  norm_num at hnn

end MathlibExtTest.Combinatorics.LorentzianIdentificationMConvexTests
