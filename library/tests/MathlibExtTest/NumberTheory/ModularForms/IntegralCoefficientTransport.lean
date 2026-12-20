/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.IntegralCoefficientTransport

open MetaMathlibExt.IntegralModelWeightOne

-- Complex conjugation commutes with multiplication by integers.
example (c : ℂ) (m : ℤ) :
    (starRingEnd ℂ).toAddMonoidHom (c * m) = (starRingEnd ℂ).toAddMonoidHom c * m :=
  map_mul_intCast _ c m

-- The coefficients of the complex conjugate of a form of weight `1` on `Γ₁(23)`, under the
-- integral structure, are the conjugates of its coefficients.
example (h : ModularForm.HasIntegralStructureGamma1 23 1) (ε : DirichletCharacter ℂ 23)
    (f : ModularForm (CongruenceSubgroup.Gamma1 23) 1) (hf : ModularForm.HasNebentypus ε f)
    (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ 23 → ∀ n, ModularFormClass.qCoeff f (p * n) +
      ε (p : ZMod 23) * (p : ℂ) ^ ((1 : ℤ) - 1) *
        (if p ∣ n then ModularFormClass.qCoeff f (n / p) else 0) =
        a p * ModularFormClass.qCoeff f n) :
    ∃ g : ModularForm (CongruenceSubgroup.Gamma1 23) 1,
      ∀ n, ModularFormClass.qCoeff g n = starRingEnd ℂ (ModularFormClass.qCoeff f n) := by
  obtain ⟨g, hg, -⟩ := exists_ringHom_conjugate_eigenform h (starRingEnd ℂ) hf ha
  exact ⟨g, hg⟩

open CongruenceSubgroup ModularFormClass MetaMathlibExt.DeligneSerre67 in
open scoped MatrixGroups ModularForm in
/-- The linear diamond operator at `-1 ∈ Γ₀(5)` negates every coefficient of a form of weight `1`. -/
example (f : ModularForm (Gamma1 5) 1) (n : ℕ) :
    qCoeffLin n (diamondGamma0Lin (Gamma0_mem.mpr rfl : (-1 : SL(2, ℤ)) ∈ Gamma0 5) f) =
      -qCoeffLin n f := by
  have hneg : Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℤ)) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  change qCoeff (⇑(diamondGamma0 (Gamma0_mem.mpr rfl : (-1 : SL(2, ℤ)) ∈ Gamma0 5) f)) n =
    -qCoeff f n
  rw [coe_diamondGamma0, hneg, ModularForm.slash_neg_one]
  have h : ((-1) ^ (1 : ℤ) * ⇑f : UpperHalfPlane → ℂ) = ⇑((-1 : ℂ) • f) := by
    ext τ
    simp
  rw [h, qCoeff_smul]
  ring

open ModularFormClass in
/-- `qCoeffLin n` is the `n`-th `q`-coefficient. -/
example (f : ModularForm (CongruenceSubgroup.Gamma1 5) 1) (n : ℕ) : qCoeffLin n f = qCoeff f n :=
  rfl

open ModularFormClass in
/-- The constant function `1`, of weight `0`, has integral `Γ₀(5)`-translates. -/
example : IsIntegralGamma0 (N := 5) (k := 0) (1 : UpperHalfPlane → ℂ) := by
  intro γ _ n
  have h := ModularForm.is_invariant_one γ
  rw [ModularForm.SL_slash] at h
  refine ⟨if n = 0 then 1 else 0, ?_⟩
  erw [h]
  simp [qCoeff, UpperHalfPlane.qExpansion_one, PowerSeries.coeff_one]
