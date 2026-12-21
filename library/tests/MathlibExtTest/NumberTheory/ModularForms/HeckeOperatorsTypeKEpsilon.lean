/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import MathlibExt.NumberTheory.ModularForms.GammaH
import MathlibExt.NumberTheory.ModularForms.HeckeOperatorsTypeKEpsilon

/-!
# Tests for Hecke operators on modular forms of type `(k, ε)`

The constant form `1` of weight `0` on `Γ₁(3)` has the trivial character. It exercises the
expansions, the parity vanishing, the cusp-form criterion and the eigenvector criteria of
`ModularForm.exists_heckeOperators_of_typeKEpsilon`.
-/

open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups ModularForm

private theorem trivial_parity : (1 : DirichletCharacter ℂ 3) (-1) = (-1 : ℂ) ^ (0 : ℤ) := by
  rw [zpow_zero, MulChar.one_apply isUnit_one.neg]

private noncomputable def constantForm : ModularForm (Gamma1 3) 0 := ModularForm.const 1

private theorem constantForm_type : HasNebentypus 1 constantForm := by
  intro γ hγ z
  have hu : IsUnit ((γ 1 1 : ℤ) : ZMod 3) := (gamma0Units 3 ⟨γ, hγ⟩).isUnit
  simp [constantForm, MulChar.one_apply hu]

private theorem constantForm_coeff (n : ℕ) :
    (qExpansion 1 (constantForm : ℍ → ℂ)).coeff n = if n = 0 then 1 else 0 := by
  have h : (constantForm : ℍ → ℂ) = 1 := funext fun z ↦ ModularForm.const_apply 1 z
  rw [h, UpperHalfPlane.qExpansion_one, PowerSeries.coeff_one]

private theorem constantForm_heckeCoeff {p : ℕ} (hp : p.Prime) (n : ℕ) :
    heckeTypeCoefficient 3 0 1 constantForm p n =
      (1 + (1 : DirichletCharacter ℂ 3) (p : ZMod 3) * (p : ℂ)⁻¹) *
        (qExpansion 1 constantForm).coeff n := by
  simp only [heckeTypeCoefficient, constantForm_coeff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpn : p * n ≠ 0 := Nat.mul_ne_zero hp.ne_zero hn.ne'
    by_cases hd : p ∣ n
    · have hdiv : n / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos).ne'
      simp [hpn, hn.ne', hd, hdiv]
    · simp [hpn, hn.ne', hd]

-- At level three, the expansion at infinity and the expansion after the inversion
-- matrix both sum to the constant form.
example (z : ℍ) :
    Function.Periodic (constantForm ∘ ofComplex) 1 ∧
      HasSum (fun n : ℕ ↦ (qExpansion 1 constantForm).coeff n *
        Function.Periodic.qParam 1 (z : ℂ) ^ n) 1 ∧
      HasSum (fun n : ℕ ↦ (qExpansion (3 : ℝ)
        ((constantForm : ℍ → ℂ) ∣[(0 : ℤ)] ModularGroup.S)).coeff n *
        Function.Periodic.qParam 3 (z : ℂ) ^ n)
        (((constantForm : ℍ → ℂ) ∣[(0 : ℤ)] ModularGroup.S) z) := by
  obtain ⟨hper, hinfty, htranslate⟩ :=
    (exists_heckeOperators_of_typeKEpsilon 3 0 1 trivial_parity).1 constantForm
  exact ⟨hper, hinfty z, htranslate ModularGroup.S z⟩

-- The nonzero constant form cannot have the odd quadratic character modulo three.
example :
    ¬ HasNebentypus ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)) constantForm := by
  intro h
  have hchar : quadraticChar (ZMod 3) (-1) = -1 := by
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    decide
  have hpar : ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)) (-1) ≠
      (-1 : ℂ) ^ (0 : ℤ) := by
    change ((quadraticChar (ZMod 3) (-1) : ℤ) : ℂ) ≠ _
    rw [hchar]
    norm_num
  have hz := (exists_heckeOperators_of_typeKEpsilon 3 0 1 trivial_parity).2.1 _ _ hpar h
  have hv := congrArg (fun f : ModularForm (Gamma1 3) 0 ↦ f UpperHalfPlane.I) hz
  exact one_ne_zero hv

-- The constant form is a simultaneous eigenvector, with eigenvalue 3/2 at two.
-- Its constant coefficient detects both its eigenvalue and its failure to be cuspidal.
example :
    ∃ (S : Submodule ℂ (ModularForm (Gamma1 3) 0)) (f : S)
      (T : (p : ℕ) → p.Prime → ¬ p ∣ 3 → Module.End ℂ S),
      (f : ModularForm (Gamma1 3) 0) = constantForm ∧
      (qExpansion 1 ((T 2 Nat.prime_two (by decide) f).1 : ℍ → ℂ)).coeff 0 = 3 / 2 ∧
      (qExpansion 1 ((T 2 Nat.prime_two (by decide) f).1 : ℍ → ℂ)).coeff 1 = 0 ∧
      (∀ p hp hpN, Module.End.HasEigenvector (T p hp hpN)
        (1 + (1 : DirichletCharacter ℂ 3) (p : ZMod 3) * (p : ℂ)⁻¹) f) ∧
      (∀ a : ℂ, Module.End.HasEigenvector (T 2 Nat.prime_two (by decide)) a f ↔ a = 3 / 2) ∧
      ¬ (∃ g : CuspForm (Gamma1 3) 0, (g : ℍ → ℂ) = (f.1 : ℍ → ℂ)) := by
  obtain ⟨S, hS, hcusp, T, hcoeff, hsingle, hall⟩ :=
    (exists_heckeOperators_of_typeKEpsilon 3 0 1 trivial_parity).2.2
  let f : S := ⟨constantForm, (hS _).mpr constantForm_type⟩
  have hf : f ≠ 0 := by
    intro hf
    have hv := congrArg (fun v : S ↦ v.1 UpperHalfPlane.I) hf
    exact one_ne_zero hv
  have h2 : ¬ 2 ∣ 3 := by decide
  have hunit : IsUnit (2 : ZMod 3) := isUnit_iff_ne_zero.mpr (by decide)
  let a : ℕ → ℂ := fun p ↦ 1 + (1 : DirichletCharacter ℂ 3) (p : ZMod 3) * (p : ℂ)⁻¹
  have hvalue : a 2 = 3 / 2 := by
    simp only [a, Nat.cast_ofNat, MulChar.one_apply hunit, one_mul]
    norm_num
  have heigen := (hall f a).mpr ⟨hf, fun _ hp _ n ↦ constantForm_heckeCoeff hp n⟩
  have hrec := ((hall f a).mp heigen).2 2 Nat.prime_two h2
  have hc0 : (qExpansion 1 f.1).coeff 0 = 1 := by simpa using constantForm_coeff 0
  have hc1 : (qExpansion 1 f.1).coeff 1 = 0 := by simpa using constantForm_coeff 1
  have he0 := (hrec 0).trans (by simpa only [hc0, mul_one] using hvalue)
  refine ⟨S, f, T, rfl, (hcoeff 2 Nat.prime_two h2 f 0).trans he0,
    (hcoeff 2 Nat.prime_two h2 f 1).trans (by rw [hrec, hc1, mul_zero]), heigen, ?_, ?_⟩
  · intro a
    constructor
    · intro ha
      have h := ((hsingle 2 Nat.prime_two h2 f a).mp ha).2 0
      simpa only [he0, hc0, mul_one] using h.symm
    · rintro rfl
      apply (hsingle 2 Nat.prime_two h2 f _).mpr
      exact ⟨hf, fun n ↦ (hrec n).trans (congrArg (· * (qExpansion 1 f.1).coeff n) hvalue)⟩
  · intro h
    have h0 := (hcusp f).mp h 1
    have hfun : (f.1 : ℍ → ℂ) = 1 := funext fun z ↦ ModularForm.const_apply 1 z
    have hslash : ((f.1 : ℍ → ℂ) ∣[(0 : ℤ)] (1 : SL(2, ℤ))) = (f.1 : ℍ → ℂ) := by
      simp
    rw [hslash, hfun, UpperHalfPlane.qExpansion_one, PowerSeries.coeff_one] at h0
    simp at h0

-- The converse cusp criterion constructs a cusp form from vanishing constants.
example (N : ℕ) [NeZero N] (k : ℤ) (ε : DirichletCharacter ℂ N)
    (hε : ε (-1) = (-1 : ℂ) ^ k) (f : ModularForm (Gamma1 N) k) (hf : HasNebentypus ε f)
    (hzero : ∀ σ : SL(2, ℤ), (qExpansion (N : ℝ) ((f : ℍ → ℂ) ∣[k] σ)).coeff 0 = 0) :
    ∃ g : CuspForm (Gamma1 N) k, (g : ℍ → ℂ) = (f : ℍ → ℂ) := by
  obtain ⟨S, hS, hcusp, _⟩ :=
    (exists_heckeOperators_of_typeKEpsilon N k ε hε).2.2
  exact (hcusp (⟨f, (hS f).mpr hf⟩ : S)).mpr hzero
