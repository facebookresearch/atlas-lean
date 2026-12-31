/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LorentzianSplittingMConvex

/-! # Variable splitting in M-convex polynomials: tests -/

@[expose] public section

namespace MathlibExtTest.Combinatorics.LorentzianSplittingMConvex

open Finsupp MvPolynomial
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

private lemma single_ne_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) {a b : ℕ} (ha : a ≠ 0) :
    single i a ≠ single j b := by
  intro h
  have := congrArg (fun f : Fin n →₀ ℕ => f i) h
  simp [hij] at this
  exact ha this

private lemma X_mul_X_eq_monomial {n : ℕ} (i j : Fin n) :
    (X i * X j : MvPolynomial (Fin n) ℝ) = monomial (single i 1 + single j 1) 1 := by
  change monomial (single i 1) (1 : ℝ) * monomial (single j 1) 1 = _
  rw [monomial_mul_monomial, mul_one]

/-- The zero polynomial in any dimension `m + 1` and degree `d` splits to `0 ∈ M (m + 2) d`. -/
private theorem zero_splitting_mem (m d : ℕ) :
    ∃ g : H (m + 2) d, g.1 = 0 ∧ g ∈ M (m + 2) d := by
  let f0 : H (m + 1) d := ⟨0, isHomogeneous_zero (Fin (m + 1)) ℝ d⟩
  have hZero : f0 ∈ M (m + 1) d := by
    refine ⟨?_, fun _ => by simp [f0]⟩
    intro α hα
    simp [f0] at hα
  obtain ⟨g, hg, hM⟩ := splitting_mem_M f0 hZero
  refine ⟨g, ?_, hM⟩
  simpa [f0] using hg

/-- Degree `0`: the constant polynomial `1 ∈ M 1 0` splits to `1 ∈ M 2 0`. -/
private theorem one_degZero_splitting :
    ∃ g : H 2 0, g.1 = 1 ∧ g ∈ M 2 0 := by
  let f : H 1 0 := ⟨1, isHomogeneous_one (Fin 1) ℝ⟩
  have hf : f ∈ M 1 0 := by
    refine ⟨?_, fun α => ?_⟩
    · intro α hα β hβ i hi
      simp only [f, Finset.mem_coe, MvPolynomial.mem_support_iff, coeff_one] at hα hβ
      have hα0 : α = 0 := by
        by_contra h
        simp [Ne.symm h] at hα
      have hβ0 : β = 0 := by
        by_contra h
        simp [Ne.symm h] at hβ
      subst hα0; subst hβ0
      omega
    · simp only [f, coeff_one]
      split_ifs <;> norm_num
  obtain ⟨g, hg, hM⟩ := splitting_mem_M f hf
  refine ⟨g, ?_, hM⟩
  simpa [f] using hg

/-- Degree `1`: `w₀ + w₁ ∈ M 2 1` splits to `w₀ + (w₁ + w₂) ∈ M 3 1`. -/
private theorem linear_degOne_splitting :
    ∃ g : H 3 1,
      g.1 = X 0 + (X 1 + X 2) ∧ g ∈ M 3 1 ∧ g.1.coeff (single 2 1) = 1 := by
  let f : H 2 1 := ⟨X 0 + X 1, (isHomogeneous_X ℝ 0).add (isHomogeneous_X ℝ 1)⟩
  have hfEq : f.1 = monomial (single 0 1) 1 + monomial (single 1 1) 1 := rfl
  have hSupp : ∀ α : Fin 2 →₀ ℕ,
      f.1.coeff α ≠ 0 → α = single 0 1 ∨ α = single 1 1 := by
    intro α hα
    simp only [hfEq, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      coeff_monomial] at hα
    by_cases h0 : single (0 : Fin 2) 1 = α
    · exact Or.inl h0.symm
    · by_cases h1 : single (1 : Fin 2) 1 = α
      · exact Or.inr h1.symm
      · simp [h0, h1] at hα
  have hNe : single (0 : Fin 2) 1 ≠ single 1 1 := single_ne_of_ne (by decide) one_ne_zero
  have hf : f ∈ M 2 1 := by
    refine ⟨?_, fun α => ?_⟩
    · intro α hα β hβ i hi
      simp only [Finset.mem_coe, MvPolynomial.mem_support_iff] at hα hβ
      rcases hSupp α hα with rfl | rfl <;> rcases hSupp β hβ with rfl | rfl
      · omega
      · have hi0 : i = 0 := by
          fin_cases i
          · rfl
          · simp at hi
        subst hi0
        refine ⟨1, by simp, ?_⟩
        rw [show (single (0 : Fin 2) 1 - single 0 1 + single 1 1) = single 1 1 by simp]
        simp [hfEq, AddMonoidAlgebra.coeff_add, MvPolynomial.mem_support_iff, hNe]
      · have hi1 : i = 1 := by
          fin_cases i
          · simp at hi
          · rfl
        subst hi1
        refine ⟨0, by simp, ?_⟩
        rw [show (single (1 : Fin 2) 1 - single 1 1 + single 0 1) = single 0 1 by simp]
        simp [hfEq, AddMonoidAlgebra.coeff_add, MvPolynomial.mem_support_iff, hNe.symm]
      · omega
    · simp only [hfEq, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_monomial]
      split_ifs <;> norm_num
  obtain ⟨g, hg, hM⟩ := splitting_mem_M f hf
  have hEq : g.1 = X 0 + (X 1 + X 2) := by
    rw [hg]
    simp [f, Fin.last]
  refine ⟨g, hEq, hM, ?_⟩
  rw [hEq, show (X 0 + (X 1 + X 2) : MvPolynomial (Fin 3) ℝ) =
      monomial (single 0 1) 1 + (monomial (single 1 1) 1 + monomial (single 2 1) 1) from rfl]
  have h02 : single (0 : Fin 3) 1 ≠ single 2 1 := single_ne_of_ne (by decide) one_ne_zero
  have h12 : single (1 : Fin 3) 1 ≠ single 2 1 := single_ne_of_ne (by decide) one_ne_zero
  simp [AddMonoidAlgebra.coeff_add, h02, h12]

/-- Degree `2` monomial `(w₁)^2 ∈ M 2 2` splits to `(w₁ + w₂)^2 ∈ M 3 2` with coefficients
`1, 2, 1` and `0` on `(w₀)^2`. -/
private theorem sq_degTwo_splitting :
    ∃ g : H 3 2,
      g.1 = (X 1 + X 2) ^ 2 ∧
        g ∈ M 3 2 ∧
        g.1.coeff (single 1 2) = 1 ∧
        g.1.coeff (single 1 1 + single 2 1) = 2 ∧
        g.1.coeff (single 2 2) = 1 ∧
        g.1.coeff (single 0 2) = 0 := by
  let f : H 2 2 := ⟨X 1 ^ 2, by simpa using (isHomogeneous_X ℝ (1 : Fin 2)).pow 2⟩
  have hMono : f.1 = monomial (single 1 2) 1 := by
    change X (1 : Fin 2) ^ 2 = _
    exact X_pow_eq_monomial
  have hf : f ∈ M 2 2 := by
    refine ⟨?_, fun α => ?_⟩
    · intro α hα β hβ i hi
      simp only [Finset.mem_coe, MvPolynomial.mem_support_iff, hMono, coeff_monomial] at hα hβ
      have hα1 : single (1 : Fin 2) 2 = α := by by_contra h; simp [h] at hα
      have hβ1 : single (1 : Fin 2) 2 = β := by by_contra h; simp [h] at hβ
      subst hα1; subst hβ1
      omega
    · rw [hMono, coeff_monomial]
      split_ifs <;> norm_num
  obtain ⟨g, hg, hM⟩ := splitting_mem_M f hf
  have hEq : g.1 = (X 1 + X 2) ^ 2 := by
    rw [hg]
    simp [f, Fin.last]
  have hExp : (X 1 + X 2 : MvPolynomial (Fin 3) ℝ) ^ 2 =
      monomial (single 1 2) 1 + monomial (single 1 1 + single 2 1) 2 + monomial (single 2 2) 1 := by
    have hX1 : (X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ 2 = monomial (single 1 2) 1 :=
      X_pow_eq_monomial
    have hX2 : (X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ 2 = monomial (single 2 2) 1 :=
      X_pow_eq_monomial
    have h12 : (2 : MvPolynomial (Fin 3) ℝ) * (X 1 * X 2) =
        monomial (single 1 1 + single 2 1) 2 := by
      rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from rfl, X_mul_X_eq_monomial,
        C_mul_monomial, mul_one]
    calc
      (X 1 + X 2 : MvPolynomial (Fin 3) ℝ) ^ 2 = X 1 ^ 2 + 2 * (X 1 * X 2) + X 2 ^ 2 := by ring
      _ = _ := by rw [hX1, h12, hX2]
  have hd12 : single (1 : Fin 3) 2 ≠ single 1 1 + single 2 1 := fun h => by
    have := congrArg (fun a : Fin 3 →₀ ℕ => a 2) h; simp at this
  have hd22 : single (2 : Fin 3) 2 ≠ single 1 1 + single 2 1 := fun h => by
    have := congrArg (fun a : Fin 3 →₀ ℕ => a 1) h; simp at this
  have hd12' : single (1 : Fin 3) 2 ≠ single 2 2 := single_ne_of_ne (by decide) (by decide)
  have hd10 : single (1 : Fin 3) 2 ≠ single 0 2 := single_ne_of_ne (by decide) (by decide)
  have hd20 : single (2 : Fin 3) 2 ≠ single 0 2 := single_ne_of_ne (by decide) (by decide)
  have hd120 : single (1 : Fin 3) 1 + single 2 1 ≠ single 0 2 := fun h => by
    have := congrArg (fun a : Fin 3 →₀ ℕ => a 1) h; simp at this
  refine ⟨g, hEq, hM, ?_, ?_, ?_, ?_⟩
  · rw [hEq, hExp]
    simp [AddMonoidAlgebra.coeff_add, coeff_monomial, hd12.symm, hd12'.symm]
  · rw [hEq, hExp]
    simp [AddMonoidAlgebra.coeff_add, coeff_monomial, hd12, hd22]
  · rw [hEq, hExp]
    simp [AddMonoidAlgebra.coeff_add, coeff_monomial, hd12', hd22.symm]
  · rw [hEq, hExp]
    simp [AddMonoidAlgebra.coeff_add, coeff_monomial, hd10, hd120, hd20]

/-- Multi-term quadratic M-convex polynomial `w₀ w₁ + w₁^2 ∈ M 2 2` splits to
`w₀ (w₁ + w₂) + (w₁ + w₂)^2 ∈ M 3 2`. -/
private theorem multiterm_degTwo_splitting :
    ∃ g : H 3 2,
      g.1 = X 0 * (X 1 + X 2) + (X 1 + X 2) ^ 2 ∧
        g ∈ M 3 2 ∧
        g.1.coeff (single 0 1 + single 2 1) = 1 ∧
        g.1.coeff (single 1 1 + single 2 1) = 2 := by
  let f : H 2 2 :=
    ⟨X 0 * X 1 + X 1 ^ 2,
      ((isHomogeneous_X ℝ 0).mul (isHomogeneous_X ℝ 1)).add
        (by simpa using (isHomogeneous_X ℝ (1 : Fin 2)).pow 2)⟩
  have hfEq : f.1 = monomial (single 0 1 + single 1 1) 1 + monomial (single 1 2) 1 := by
    change X (0 : Fin 2) * X 1 + X 1 ^ 2 = _
    rw [X_mul_X_eq_monomial, X_pow_eq_monomial]
  have hSupp : ∀ α : Fin 2 →₀ ℕ,
      f.1.coeff α ≠ 0 → α = single 0 1 + single 1 1 ∨ α = single 1 2 := by
    intro α hα
    simp only [hfEq, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      coeff_monomial] at hα
    by_cases h1 : single (0 : Fin 2) 1 + single 1 1 = α
    · exact Or.inl h1.symm
    · by_cases h2 : single (1 : Fin 2) 2 = α
      · exact Or.inr h2.symm
      · simp [h1, h2] at hα
  have hNe : single (1 : Fin 2) 2 ≠ single 0 1 + single 1 1 := fun h => by
    have := congrArg (fun a : Fin 2 →₀ ℕ => a 0) h; simp at this
  have hMem₁ : single (0 : Fin 2) 1 + single 1 1 ∈ f.1.support := by
    rw [MvPolynomial.mem_support_iff, hfEq]
    simp [AddMonoidAlgebra.coeff_add, coeff_monomial, hNe]
  have hMem₂ : single (1 : Fin 2) 2 ∈ f.1.support := by
    rw [MvPolynomial.mem_support_iff, hfEq]
    simp [AddMonoidAlgebra.coeff_add, coeff_monomial, hNe.symm]
  have hf : f ∈ M 2 2 := by
    refine ⟨?_, fun α => ?_⟩
    · intro α hα β hβ i hi
      simp only [Finset.mem_coe, MvPolynomial.mem_support_iff] at hα hβ
      rcases hSupp α hα with rfl | rfl <;> rcases hSupp β hβ with rfl | rfl
      · omega
      · have hi0 : i = 0 := by
          fin_cases i
          · rfl
          · simp at hi
        subst hi0
        refine ⟨1, by simp, ?_⟩
        rw [show (single (0 : Fin 2) 1 + single 1 1 - single 0 1 + single 1 1) = single 1 2 by
          ext k; fin_cases k <;> simp]
        exact hMem₂
      · have hi1 : i = 1 := by
          fin_cases i
          · simp at hi
          · rfl
        subst hi1
        refine ⟨0, by simp, ?_⟩
        rw [show (single (1 : Fin 2) 2 - single 1 1 + single 0 1) =
            single 0 1 + single 1 1 by ext k; fin_cases k <;> simp]
        exact hMem₁
      · omega
    · simp only [hfEq, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_monomial]
      split_ifs <;> positivity
  obtain ⟨g, hg, hM⟩ := splitting_mem_M f hf
  have hEq : g.1 = X 0 * (X 1 + X 2) + (X 1 + X 2) ^ 2 := by
    rw [hg]
    simp [f, Fin.last]
  have hExp : (X 0 * (X 1 + X 2) + (X 1 + X 2) ^ 2 : MvPolynomial (Fin 3) ℝ) =
      monomial (single 0 1 + single 1 1) 1 + monomial (single 0 1 + single 2 1) 1 +
        monomial (single 1 2) 1 + monomial (single 1 1 + single 2 1) 2 +
        monomial (single 2 2) 1 := by
    have h01 : (X (0 : Fin 3) * X 1 : MvPolynomial (Fin 3) ℝ) =
        monomial (single 0 1 + single 1 1) 1 := X_mul_X_eq_monomial 0 1
    have h02 : (X (0 : Fin 3) * X 2 : MvPolynomial (Fin 3) ℝ) =
        monomial (single 0 1 + single 2 1) 1 := X_mul_X_eq_monomial 0 2
    have h11 : (X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ 2 = monomial (single 1 2) 1 :=
      X_pow_eq_monomial
    have h12 : (2 : MvPolynomial (Fin 3) ℝ) * (X 1 * X 2) =
        monomial (single 1 1 + single 2 1) 2 := by
      rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from rfl, X_mul_X_eq_monomial,
        C_mul_monomial, mul_one]
    have h22 : (X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ 2 = monomial (single 2 2) 1 :=
      X_pow_eq_monomial
    calc
      (X 0 * (X 1 + X 2) + (X 1 + X 2) ^ 2 : MvPolynomial (Fin 3) ℝ) =
          X 0 * X 1 + X 0 * X 2 + X 1 ^ 2 + 2 * (X 1 * X 2) + X 2 ^ 2 := by ring
      _ = _ := by rw [h01, h02, h11, h12, h22]
  refine ⟨g, hEq, hM, ?_, ?_⟩
  · rw [hEq, hExp]
    have hd1 : single (0 : Fin 3) 1 + single 1 1 ≠ single 0 1 + single 2 1 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 2) h; simp at this
    have hd2 : single (1 : Fin 3) 2 ≠ single 0 1 + single 2 1 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 0) h; simp at this
    have hd3 : single (1 : Fin 3) 1 + single 2 1 ≠ single 0 1 + single 2 1 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 0) h; simp at this
    have hd4 : single (2 : Fin 3) 2 ≠ single 0 1 + single 2 1 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 0) h; simp at this
    simp [AddMonoidAlgebra.coeff_add, hd1, hd2, hd3, hd4]
  · rw [hEq, hExp]
    have hd1 : single (0 : Fin 3) 1 + single 1 1 ≠ single 1 1 + single 2 1 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 0) h; simp at this
    have hd2 : single (0 : Fin 3) 1 + single 2 1 ≠ single 1 1 + single 2 1 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 0) h; simp at this
    have hd3 : single (1 : Fin 3) 2 ≠ single 1 1 + single 2 1 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 2) h; simp at this
    have hd4 : single (2 : Fin 3) 2 ≠ single 1 1 + single 2 1 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 1) h; simp at this
    simp [AddMonoidAlgebra.coeff_add, hd1, hd2, hd3, hd4]

/-- Exercise both exchange branches in the split support `w₀ (w₁ + w₂) + (w₁ + w₂)^2`:
from `(0,2,0)` towards `(0,0,2)` at coordinate `1`, and from `(1,1,0)` towards `(0,0,2)`
at coordinate `0`, checking both land at `(0,1,1)` in the split output support. -/
private theorem multiterm_degTwo_exchange :
    ∃ g : H 3 2,
      g.1 = X 0 * (X 1 + X 2) + (X 1 + X 2) ^ 2 ∧
        (∃ j : Fin 3, (single (1 : Fin 3) 2 : Fin 3 →₀ ℕ) j <
            (single (2 : Fin 3) 2 : Fin 3 →₀ ℕ) j ∧
          (single (1 : Fin 3) 2 - single 1 1 + single j 1 : Fin 3 →₀ ℕ) =
            single 1 1 + single 2 1 ∧
          single (1 : Fin 3) 1 + single 2 1 ∈ g.1.support) ∧
        (∃ j : Fin 3, (single (0 : Fin 3) 1 + single 1 1 : Fin 3 →₀ ℕ) j <
            (single (2 : Fin 3) 2 : Fin 3 →₀ ℕ) j ∧
          (single (0 : Fin 3) 1 + single 1 1 - single 0 1 + single j 1 : Fin 3 →₀ ℕ) =
            single 1 1 + single 2 1 ∧
          single (1 : Fin 3) 1 + single 2 1 ∈ g.1.support) := by
  obtain ⟨g, hEq, hM, _, _⟩ := multiterm_degTwo_splitting
  have hExp : g.1 =
      monomial (single 0 1 + single 1 1) 1 + monomial (single 0 1 + single 2 1) 1 +
        monomial (single 1 2) 1 + monomial (single 1 1 + single 2 1) 2 +
        monomial (single 2 2) 1 := by
    rw [hEq]
    have h01 : (X (0 : Fin 3) * X 1 : MvPolynomial (Fin 3) ℝ) =
        monomial (single 0 1 + single 1 1) 1 := X_mul_X_eq_monomial 0 1
    have h02 : (X (0 : Fin 3) * X 2 : MvPolynomial (Fin 3) ℝ) =
        monomial (single 0 1 + single 2 1) 1 := X_mul_X_eq_monomial 0 2
    have h11 : (X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ 2 = monomial (single 1 2) 1 :=
      X_pow_eq_monomial
    have h12 : (2 : MvPolynomial (Fin 3) ℝ) * (X 1 * X 2) =
        monomial (single 1 1 + single 2 1) 2 := by
      rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from rfl, X_mul_X_eq_monomial,
        C_mul_monomial, mul_one]
    have h22 : (X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ 2 = monomial (single 2 2) 1 :=
      X_pow_eq_monomial
    calc
      (X 0 * (X 1 + X 2) + (X 1 + X 2) ^ 2 : MvPolynomial (Fin 3) ℝ) =
          X 0 * X 1 + X 0 * X 2 + X 1 ^ 2 + 2 * (X 1 * X 2) + X 2 ^ 2 := by ring
      _ = _ := by rw [h01, h02, h11, h12, h22]
  have hMem020 : single (1 : Fin 3) 2 ∈ (g.1.support : Set (Fin 3 →₀ ℕ)) := by
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff, hExp]
    have hd1 : single (0 : Fin 3) 1 + single 1 1 ≠ single 1 2 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 0) h; simp at this
    have hd2 : single (0 : Fin 3) 1 + single 2 1 ≠ single 1 2 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 0) h; simp at this
    have hd3 : single (1 : Fin 3) 1 + single 2 1 ≠ single 1 2 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 2) h; simp at this
    have hd4 : single (2 : Fin 3) 2 ≠ single 1 2 := single_ne_of_ne (by decide) (by decide)
    simp [AddMonoidAlgebra.coeff_add, hd1, hd2, hd3, hd4]
  have hMem002 : single (2 : Fin 3) 2 ∈ (g.1.support : Set (Fin 3 →₀ ℕ)) := by
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff, hExp]
    have hd1 : single (0 : Fin 3) 1 + single 1 1 ≠ single 2 2 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 0) h; simp at this
    have hd2 : single (0 : Fin 3) 1 + single 2 1 ≠ single 2 2 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 0) h; simp at this
    have hd3 : single (1 : Fin 3) 2 ≠ single 2 2 := single_ne_of_ne (by decide) (by decide)
    have hd4 : single (1 : Fin 3) 1 + single 2 1 ≠ single 2 2 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 1) h; simp at this
    simp [AddMonoidAlgebra.coeff_add, hd1, hd2, hd3, hd4]
  have hMem110 : single (0 : Fin 3) 1 + single 1 1 ∈ (g.1.support : Set (Fin 3 →₀ ℕ)) := by
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff, hExp]
    have hd1 : single (0 : Fin 3) 1 + single 2 1 ≠ single 0 1 + single 1 1 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 2) h; simp at this
    have hd2 : single (1 : Fin 3) 2 ≠ single 0 1 + single 1 1 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 0) h; simp at this
    have hd3 : single (1 : Fin 3) 1 + single 2 1 ≠ single 0 1 + single 1 1 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 0) h; simp at this
    have hd4 : single (2 : Fin 3) 2 ≠ single 0 1 + single 1 1 := fun h => by
      have := congrArg (fun a : Fin 3 →₀ ℕ => a 0) h; simp at this
    simp [AddMonoidAlgebra.coeff_add, hd1, hd2, hd3, hd4]
  obtain ⟨j₁, hj₁_lt, hj₁_mem⟩ :=
    hM.1 (single 1 2) hMem020 (single 2 2) hMem002 1 (by simp)
  have hj₁_eq : j₁ = 2 := by
    fin_cases j₁
    · simp at hj₁_lt
    · simp at hj₁_lt
    · rfl
  have hVec₁ : single (1 : Fin 3) 2 - single 1 1 + single j₁ 1 = single 1 1 + single 2 1 := by
    subst hj₁_eq
    ext k
    fin_cases k <;> simp
  obtain ⟨j₂, hj₂_lt, hj₂_mem⟩ :=
    hM.1 (single 0 1 + single 1 1) hMem110 (single 2 2) hMem002 0 (by simp)
  have hj₂_eq : j₂ = 2 := by
    fin_cases j₂
    · simp at hj₂_lt
    · simp at hj₂_lt
    · rfl
  have hVec₂ :
      single (0 : Fin 3) 1 + single 1 1 - single 0 1 + single j₂ 1 =
        single 1 1 + single 2 1 := by
    subst hj₂_eq
    ext k
    fin_cases k <;> simp
  have hSupp₁ : single (1 : Fin 3) 1 + single 2 1 ∈ g.1.support := by
    rw [← hVec₁]
    exact hj₁_mem
  have hSupp₂ : single (1 : Fin 3) 1 + single 2 1 ∈ g.1.support := by
    rw [← hVec₂]
    exact hj₂_mem
  exact ⟨g, hEq,
    ⟨j₁, hj₁_lt, hVec₁, hSupp₁⟩,
    ⟨j₂, hj₂_lt, hVec₂, hSupp₂⟩⟩

end MathlibExtTest.Combinatorics.LorentzianSplittingMConvex
