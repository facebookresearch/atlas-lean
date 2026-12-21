/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.QuadraticEndemicEquilibrium

/-!
# Tests for the quadratic endemic-equilibrium condition

This module instantiates `endemic_equilibrium_classification` on concrete
scalar models (`E = ℝ`, force of infection the identity, equilibria `0` and
the positive roots), one per case of the classification: `R₀ > 1`; `b₁ < 0`
with `b₂ = 0`; `b₁ < 0` with vanishing discriminant (including the double-root
value and factorization); `R₀ < 1` with `b₁ < 0` and positive discriminant;
the no-equilibrium case; the `b₁ ≥ 0` case; and the discriminant identity.
-/

namespace DomainsTest.Biology.QuadraticEndemicEquilibrium

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open Domains.Biology.QuadraticEndemicEquilibrium

/-- Every positive test equilibrium satisfies the quadratic. -/
private theorem test_hquadratic (b₀ b₁ b₂ : ℝ) (e : ℝ)
    (he : e = 0 ∨ (0 < e ∧ b₀ * e ^ 2 + b₁ * e + b₂ = 0)) (hpos : 0 < e) :
    b₀ * e ^ 2 + b₁ * e + b₂ = 0 := by
  rcases he with rfl | h
  · exact absurd hpos (lt_irrefl 0)
  · exact h.2

/-- The identity force is injective on test equilibria. -/
private theorem test_hinjective (b₀ b₁ b₂ : ℝ) (e e' : ℝ)
    (_ : e = 0 ∨ (0 < e ∧ b₀ * e ^ 2 + b₁ * e + b₂ = 0)) (_ : 0 < e)
    (_ : e' = 0 ∨ (0 < e' ∧ b₀ * e' ^ 2 + b₁ * e' + b₂ = 0)) (_ : 0 < e')
    (h : (fun x : ℝ => x) e = (fun x : ℝ => x) e') : e = e' := h

/-- Every positive root is the force of a test equilibrium. -/
private theorem test_hsurjective (b₀ b₁ b₂ : ℝ) (x : ℝ) (hx0 : 0 < x)
    (hx : b₀ * x ^ 2 + b₁ * x + b₂ = 0) :
    ∃ e, (e = 0 ∨ (0 < e ∧ b₀ * e ^ 2 + b₁ * e + b₂ = 0)) ∧
      (fun y : ℝ => y) e = x :=
  ⟨x, Or.inr ⟨hx0, hx⟩, rfl⟩

/-- Case `R₀ > 1`: one endemic equilibrium (root `1` of `x ^ 2 - 1`). -/
example : {e : ℝ | (e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + 0 * e + (-1) = 0)) ∧
    0 < e}.encard = 1 := by
  set F : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1 with hF_def
  set V : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • 1 with hV_def
  have hR0 : R0 F V = 2 := by
    rw [hF_def, hV_def,
      R0_smul_one_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
        (show (0 : ℝ) < 1 by norm_num)]
    norm_num
  have H := endemic_equilibrium_classification (ι := Fin 1) (E := ℝ) F V
    (fun e => e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + 0 * e + (-1) = 0))
    (fun e => e) 0 ⟨Or.inl rfl, rfl⟩ 1 0 (-1) (by norm_num)
    (by rw [hR0]; norm_num) (by rw [hR0]; norm_num) (by rw [hR0]; norm_num)
    (test_hquadratic 1 0 (-1)) (test_hinjective 1 0 (-1))
    (test_hsurjective 1 0 (-1))
  exact H.1 (by rw [hR0]; norm_num)

/-- Case `b₁ < 0`, `b₂ = 0`: one endemic equilibrium (root `1`, zero excluded). -/
example : {e : ℝ | (e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + (-1) * e + 0 = 0)) ∧
    0 < e}.encard = 1 := by
  set F : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • 1 with hF_def
  set V : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • 1 with hV_def
  have hR0 : R0 F V = 1 := by
    rw [hF_def, hV_def,
      R0_smul_one_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
        (show (0 : ℝ) < 1 by norm_num)]
    norm_num
  have H := endemic_equilibrium_classification (ι := Fin 1) (E := ℝ) F V
    (fun e => e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + (-1) * e + 0 = 0))
    (fun e => e) 0 ⟨Or.inl rfl, rfl⟩ 1 (-1) 0 (by norm_num)
    (by rw [hR0]; norm_num) (by rw [hR0]; norm_num) (by rw [hR0]; norm_num)
    (test_hquadratic 1 (-1) 0) (test_hinjective 1 (-1) 0)
    (test_hsurjective 1 (-1) 0)
  exact H.2.1 ⟨by norm_num, Or.inl rfl⟩

/-- Case `b₁ < 0`, discriminant zero: one endemic equilibrium (double root `1`). -/
example : {e : ℝ | (e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + (-2) * e + 1 = 0)) ∧
    0 < e}.encard = 1 := by
  set F : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • 1 with hF_def
  set V : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1 with hV_def
  have hR0 : R0 F V = 1 / 2 := by
    rw [hF_def, hV_def,
      R0_smul_one_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
        (show (0 : ℝ) < 2 by norm_num)]
  have hΔ : discrim (1 : ℝ) (-2) 1 = 0 := by unfold discrim; norm_num
  have H := endemic_equilibrium_classification (ι := Fin 1) (E := ℝ) F V
    (fun e => e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + (-2) * e + 1 = 0))
    (fun e => e) 0 ⟨Or.inl rfl, rfl⟩ 1 (-2) 1 (by norm_num)
    (by rw [hR0]; norm_num) (by rw [hR0]; norm_num) (by rw [hR0]; norm_num)
    (test_hquadratic 1 (-2) 1) (test_hinjective 1 (-2) 1)
    (test_hsurjective 1 (-2) 1)
  exact H.2.1 ⟨by norm_num, Or.inr hΔ⟩

/-- Case `R₀ < 1`, `b₁ < 0`, positive discriminant: two endemic equilibria. -/
example : {e : ℝ | (e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + (-3) * e + 2 = 0)) ∧
    0 < e}.encard = 2 ∧
    (0 : ℝ) ∉ {e : ℝ | (e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + (-3) * e + 2 = 0)) ∧
      0 < e} := by
  set F : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • 1 with hF_def
  set V : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1 with hV_def
  have hR0 : R0 F V = 1 / 2 := by
    rw [hF_def, hV_def,
      R0_smul_one_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
        (show (0 : ℝ) < 2 by norm_num)]
  have hΔ : 0 < discrim (1 : ℝ) (-3) 2 := by unfold discrim; norm_num
  have H := endemic_equilibrium_classification (ι := Fin 1) (E := ℝ) F V
    (fun e => e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + (-3) * e + 2 = 0))
    (fun e => e) 0 ⟨Or.inl rfl, rfl⟩ 1 (-3) 2 (by norm_num)
    (by rw [hR0]; norm_num) (by rw [hR0]; norm_num) (by rw [hR0]; norm_num)
    (test_hquadratic 1 (-3) 2) (test_hinjective 1 (-3) 2)
    (test_hsurjective 1 (-3) 2)
  exact H.2.2.1 ⟨by rw [hR0]; norm_num, by norm_num, hΔ⟩

/-- Otherwise case with `R₀ < 1`, `b₁ < 0` and negative discriminant:
no endemic equilibrium. -/
example : {e : ℝ | (e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + (-1) * e + 1 = 0)) ∧
    0 < e}.encard = 0 := by
  set F : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • 1 with hF_def
  set V : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1 with hV_def
  have hR0 : R0 F V = 1 / 2 := by
    rw [hF_def, hV_def,
      R0_smul_one_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
        (show (0 : ℝ) < 2 by norm_num)]
  have hΔ : ¬ 0 < discrim (1 : ℝ) (-1) 1 := by unfold discrim; norm_num
  have hN : ¬ (1 < R0 F V ∨ ((-1 : ℝ) < 0 ∧ ((1 : ℝ) = 0 ∨ discrim (1 : ℝ) (-1) 1 = 0)) ∨
      (R0 F V < 1 ∧ (-1 : ℝ) < 0 ∧ 0 < discrim (1 : ℝ) (-1) 1)) := by
    rintro (h | h | h)
    · rw [hR0] at h; norm_num at h
    · rcases h.2 with h | h <;> norm_num [discrim] at h
    · exact hΔ h.2.2
  have H := endemic_equilibrium_classification (ι := Fin 1) (E := ℝ) F V
    (fun e => e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + (-1) * e + 1 = 0))
    (fun e => e) 0 ⟨Or.inl rfl, rfl⟩ 1 (-1) 1 (by norm_num)
    (by rw [hR0]; norm_num) (by rw [hR0]; norm_num) (by rw [hR0]; norm_num)
    (test_hquadratic 1 (-1) 1) (test_hinjective 1 (-1) 1)
    (test_hsurjective 1 (-1) 1)
  exact H.2.2.2.1 hN

/-- Case `b₁ ≥ 0`, `R₀ ≤ 1`: no endemic equilibrium. -/
example : {e : ℝ | (e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + 1 * e + 1 = 0)) ∧
    0 < e}.encard = 0 := by
  set F : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • 1 with hF_def
  set V : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1 with hV_def
  have hR0 : R0 F V = 1 / 2 := by
    rw [hF_def, hV_def,
      R0_smul_one_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
        (show (0 : ℝ) < 2 by norm_num)]
  have H := endemic_equilibrium_classification (ι := Fin 1) (E := ℝ) F V
    (fun e => e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + 1 * e + 1 = 0))
    (fun e => e) 0 ⟨Or.inl rfl, rfl⟩ 1 1 1 (by norm_num)
    (by rw [hR0]; norm_num) (by rw [hR0]; norm_num) (by rw [hR0]; norm_num)
    (test_hquadratic 1 1 1) (test_hinjective 1 1 1)
    (test_hsurjective 1 1 1)
  exact H.2.2.2.2.1 ⟨by norm_num, by rw [hR0]; norm_num⟩

/-- Double-root case: `R₀ < 1`, positive root, one endemic equilibrium. -/
example : R0 ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) < 1 ∧
    0 < -(-2 : ℝ) / (2 * 1) ∧
    {e : ℝ | (e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + (-2) * e + 1 = 0)) ∧
      0 < e}.encard = 1 := by
  set F : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • 1 with hF_def
  set V : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1 with hV_def
  have hR0 : R0 F V = 1 / 2 := by
    rw [hF_def, hV_def,
      R0_smul_one_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
        (show (0 : ℝ) < 2 by norm_num)]
  have hΔ : discrim (1 : ℝ) (-2) 1 = 0 := by unfold discrim; norm_num
  have H := endemic_equilibrium_classification (ι := Fin 1) (E := ℝ) F V
    (fun e => e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + (-2) * e + 1 = 0))
    (fun e => e) 0 ⟨Or.inl rfl, rfl⟩ 1 (-2) 1 (by norm_num)
    (by rw [hR0]; norm_num) (by rw [hR0]; norm_num) (by rw [hR0]; norm_num)
    (test_hquadratic 1 (-2) 1) (test_hinjective 1 (-2) 1)
    (test_hsurjective 1 (-2) 1)
  obtain ⟨hR0lt, hpos, hcard, _, _⟩ :=
    H.2.2.2.2.2.1 ⟨by norm_num, by norm_num, hΔ⟩
  rw [hF_def, hV_def] at hR0lt
  exact ⟨hR0lt, hpos, hcard⟩

/-- Double-root case: every endemic equilibrium has force `1`. -/
example : ∀ e ∈ {e : ℝ | (e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + (-2) * e + 1 = 0)) ∧
    0 < e}, e = 1 := by
  set F : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • 1 with hF_def
  set V : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1 with hV_def
  have hR0 : R0 F V = 1 / 2 := by
    rw [hF_def, hV_def,
      R0_smul_one_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
        (show (0 : ℝ) < 2 by norm_num)]
  have hΔ : discrim (1 : ℝ) (-2) 1 = 0 := by unfold discrim; norm_num
  have H := endemic_equilibrium_classification (ι := Fin 1) (E := ℝ) F V
    (fun e => e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + (-2) * e + 1 = 0))
    (fun e => e) 0 ⟨Or.inl rfl, rfl⟩ 1 (-2) 1 (by norm_num)
    (by rw [hR0]; norm_num) (by rw [hR0]; norm_num) (by rw [hR0]; norm_num)
    (test_hquadratic 1 (-2) 1) (test_hinjective 1 (-2) 1)
    (test_hsurjective 1 (-2) 1)
  obtain ⟨_, _, _, hforce, _⟩ :=
    H.2.2.2.2.2.1 ⟨by norm_num, by norm_num, hΔ⟩
  have hval : (-(-2 : ℝ)) / (2 * 1) = 1 := by norm_num
  intro e he
  have h := hforce e he
  rwa [hval] at h

/-- Double-root case: the quadratic factors as `(x - 1) ^ 2`. -/
example : ∀ x : ℝ, 1 * x ^ 2 + (-2) * x + 1 = 1 * (x - 1) ^ 2 := by
  set F : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • 1 with hF_def
  set V : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1 with hV_def
  have hR0 : R0 F V = 1 / 2 := by
    rw [hF_def, hV_def,
      R0_smul_one_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
        (show (0 : ℝ) < 2 by norm_num)]
  have hΔ : discrim (1 : ℝ) (-2) 1 = 0 := by unfold discrim; norm_num
  have H := endemic_equilibrium_classification (ι := Fin 1) (E := ℝ) F V
    (fun e => e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + (-2) * e + 1 = 0))
    (fun e => e) 0 ⟨Or.inl rfl, rfl⟩ 1 (-2) 1 (by norm_num)
    (by rw [hR0]; norm_num) (by rw [hR0]; norm_num) (by rw [hR0]; norm_num)
    (test_hquadratic 1 (-2) 1) (test_hinjective 1 (-2) 1)
    (test_hsurjective 1 (-2) 1)
  obtain ⟨_, _, _, _, hfac⟩ :=
    H.2.2.2.2.2.1 ⟨by norm_num, by norm_num, hΔ⟩
  have hval : (-(-2 : ℝ)) / (2 * 1) = 1 := by norm_num
  intro x
  have h := hfac x
  rwa [hval] at h

/-- Discriminant identity on a concrete instance. -/
example : (-2 : ℝ) ^ 2 = 4 * 1 * 1 := by
  set F : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • 1 with hF_def
  set V : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1 with hV_def
  have hR0 : R0 F V = 1 / 2 := by
    rw [hF_def, hV_def,
      R0_smul_one_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
        (show (0 : ℝ) < 2 by norm_num)]
  have hΔ : discrim (1 : ℝ) (-2) 1 = 0 := by unfold discrim; norm_num
  have H := endemic_equilibrium_classification (ι := Fin 1) (E := ℝ) F V
    (fun e => e = 0 ∨ (0 < e ∧ (1 : ℝ) * e ^ 2 + (-2) * e + 1 = 0))
    (fun e => e) 0 ⟨Or.inl rfl, rfl⟩ 1 (-2) 1 (by norm_num)
    (by rw [hR0]; norm_num) (by rw [hR0]; norm_num) (by rw [hR0]; norm_num)
    (test_hquadratic 1 (-2) 1) (test_hinjective 1 (-2) 1)
    (test_hsurjective 1 (-2) 1)
  exact H.2.2.2.2.2.2.mp hΔ

end DomainsTest.Biology.QuadraticEndemicEquilibrium
