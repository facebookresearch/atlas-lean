/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.MvPolynomial.LotkaVolterraDarboux

/-! # Clients for Darboux factorization in the skew-symmetric Lotka–Volterra system -/

open MvPolynomial

local notation "x₁" => (X 0 : MvPolynomial (Fin 3) ℂ)
local notation "x₂" => (X 1 : MvPolynomial (Fin 3) ℂ)
local notation "x₃" => (X 2 : MvPolynomial (Fin 3) ℂ)

/-- At degree two, the positive multiples of one and negative multiples of one are disjoint. -/
private theorem nonresonant_two : LotkaVolterraNonresonant 2 1 (-1) := by
  intro p q hp _ hq _
  have hp' : (0 : ℝ) < p := by exact_mod_cast (Nat.succ_le_iff.mp hp)
  have hq' : (0 : ℝ) < q := by exact_mod_cast (Nat.succ_le_iff.mp hq)
  simpa using ne_of_gt (lt_trans (neg_lt_zero.mpr hq') hp')

-- A nonzero coefficient of X 1 can force divisibility by X 0 for an arbitrary input.
private theorem X_zero_dvd_of_cofactor {f : MvPolynomial (Fin 3) ℂ}
    (hf : f ≠ 0) (hhom : f.IsHomogeneous 2) (hD : skewSymmetricLotkaVolterraDerivation 1 0 1 f = x₂ * f) :
    x₁ ∣ f := by
  have hcofactor : skewSymmetricLotkaVolterraDerivation 1 0 1 f =
      (C 0 * x₁ + C 1 * x₂ + C 0 * x₃) * f := by
    simpa using hD
  obtain ⟨i, j, k, I, -, hfactor, -, hbeta, -⟩ :=
    darboux_factorization_of_skewSymmetricLotkaVolterraDerivation_eq_mul 2 1 0 1 0 1 0 _
      hf hhom hcofactor (Or.inl ⟨rfl, nonresonant_two⟩)
  have hi : i ≠ 0 := by
    rintro rfl
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hreal : (1 : ℝ) = -(k : ℝ) := by
      exact_mod_cast (show (1 : ℂ) = -(k : ℂ) by simpa using hbeta)
    linarith
  rw [hfactor]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_pow_self _ hi) _) _) _

-- The degree-two example has a nonconstant first integral and a nonzero cofactor.
example : x₁ ∣ x₁ * (x₁ + x₂ + x₃) := by
  have hsum : (x₁ + x₂ + x₃).IsHomogeneous 1 :=
    ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).add (isHomogeneous_X _ _)
  have hhom : (x₁ * (x₁ + x₂ + x₃)).IsHomogeneous 2 :=
    (isHomogeneous_X _ _).mul hsum
  have hsum_ne : x₁ + x₂ + x₃ ≠ 0 := by
    intro h
    have hval := congrArg (eval fun _ : Fin 3 => (1 : ℂ)) h
    norm_num at hval
  have hD : skewSymmetricLotkaVolterraDerivation 1 0 1 (x₁ * (x₁ + x₂ + x₃)) =
      x₂ * (x₁ * (x₁ + x₂ + x₃)) := by
    simp [Derivation.leibniz, skewSymmetricLotkaVolterraVectorField, smul_eq_mul]
    ring
  exact X_zero_dvd_of_cofactor (mul_ne_zero (X_ne_zero _) hsum_ne) hhom hD

-- The all-nonzero parameter case produces a zero-derivative factor with the signed cofactor.
example :
    ∃ i j k : ℕ, ∃ I : MvPolynomial (Fin 3) ℂ,
      skewSymmetricLotkaVolterraDerivation 1 2 3 I = 0 ∧ x₁ = x₁ ^ i * x₂ ^ j * x₃ ^ k * I ∧
      (2 : ℂ) = 2 * i + 3 * j := by
  have at_one {a b : ℝ} (hab : a ≠ b) : LotkaVolterraNonresonant 1 a b := by
    intro p q hp hp' hq hq'
    obtain rfl : p = 1 := le_antisymm hp' hp
    obtain rfl : q = 1 := le_antisymm hq' hq
    simpa using hab
  have hD :
      skewSymmetricLotkaVolterraDerivation 1 2 3 x₁ = (C 0 * x₁ + C 1 * x₂ + C 2 * x₃) * x₁ := by
    simp [skewSymmetricLotkaVolterraVectorField]
    ring
  -- The explicit application keeps the expected cofactor sign visible.
  obtain ⟨i, j, k, I, hI, hfactor, -, -, hgamma⟩ :=
    darboux_factorization_of_skewSymmetricLotkaVolterraDerivation_eq_mul 1 1 2 3 0 1 2 x₁
      (X_ne_zero _) (isHomogeneous_X _ _) hD
      (Or.inr ⟨by norm_num, by norm_num, by norm_num,
        at_one (by norm_num),
        at_one (by norm_num), at_one (by norm_num)⟩)
  exact ⟨i, j, k, I, hI, hfactor, by simpa using hgamma⟩

example : LotkaVolterraNonresonant 1 1 (-1) :=
  nonresonant_two.mono (by decide)

-- Degree zero has no positive integers in its nonresonance test, even at equal parameters.
example : LotkaVolterraNonresonant 0 1 1 := by
  intro p q hp hp' _ _
  omega

-- For r = s = 1 the pair (-r, -s) resonates at degree one.
example : ¬ LotkaVolterraNonresonant 1 (-1) (-1) := by
  intro h
  exact h 1 1 le_rfl le_rfl le_rfl le_rfl rfl

-- Standalone necessity witness for the nonresonance of (-r, -s) in the all-nonzero branch.
-- This resonant degree-one polynomial has cofactor -X 0 and fails the factorization conclusion.
example :
    x₂ + x₃ ≠ 0 ∧ (x₂ + x₃).IsHomogeneous 1 ∧
      skewSymmetricLotkaVolterraDerivation 1 1 2 (x₂ + x₃) = (C (-1) * x₁) * (x₂ + x₃) ∧
      ¬ ∃ i j k : ℕ, ∃ I : MvPolynomial (Fin 3) ℂ,
        skewSymmetricLotkaVolterraDerivation 1 1 2 I = 0 ∧ x₂ + x₃ = x₁ ^ i * x₂ ^ j * x₃ ^ k * I ∧
        (-1 : ℂ) = -(j : ℂ) - k ∧ (0 : ℂ) = i - 2 * k ∧ (0 : ℂ) = i + 2 * j := by
  refine ⟨?_, (isHomogeneous_X _ _).add (isHomogeneous_X _ _), ?_, ?_⟩
  · intro h
    have hval := congrArg (eval fun _ : Fin 3 => (1 : ℂ)) h
    norm_num at hval
  · simp [skewSymmetricLotkaVolterraVectorField]
    ring
  · rintro ⟨i, j, k, I, -, hfactor, halpha, -, -⟩
    have hj : j = 0 := by
      by_contra h
      have hval := congrArg (eval ![0, 0, 1]) hfactor
      simp [zero_pow h] at hval
    have hk : k = 0 := by
      by_contra h
      have hval := congrArg (eval ![0, 1, 0]) hfactor
      simp [zero_pow h] at hval
    norm_num [hj, hk] at halpha
