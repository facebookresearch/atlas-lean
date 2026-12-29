/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_WLight_exists_monicRel_j_of_mdifferentiable_levelFraction.lean`
and
`P2M/Sol/S_WLight_exists_monicRel_j_of_mdifferentiable_levelFraction.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.NumberTheory.ModularForms.Discriminant
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.FrickeModularity
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.FrickeOrbit
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.LevelOneHauptmodul
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.MDifferentiableDivMonicRel

/-!
# Integrality over `ℂ[j]` of holomorphic quotients of Fricke polynomials

This file shows that holomorphic quotients of polynomials in the Fricke functions are integral
over `ℂ[j]`. Throughout, `j = E₄³ / Δ` and, for `v : Fin 2 → ZMod N`, the Fricke function is
`f_v τ = -(E₄ τ E₆ τ / Δ τ) / 2592 · (2πi)⁻² ℘_τ((v₀ τ + v₁) / N)`, where `℘_τ` is the
Weierstrass function of the lattice `ℤτ + ℤ`.

## Main statement

* `ModularForm.exists_monicRel_j_of_mdifferentiable_levelFraction`
-/
namespace FrickeFunctions.LevelFractionMonicRel

noncomputable section

open Complex
open Real
open UpperHalfPlane
open ModularForm
open Polynomial
open Real.Polynomial
open scoped Manifold MatrixGroups ModularForm

namespace Aux
open Aux

section JfFacts

private lemma isBoundedAtImInfty_discriminant : IsBoundedAtImInfty (⇑CuspForm.discriminant : ℍ →
    ℂ) :=
  (CuspFormClass.zero_at_infty CuspForm.discriminant).boundedAtFilter

private lemma isBoundedAtImInfty_discPow (n : ℕ) :
    IsBoundedAtImInfty (⇑CuspForm.discriminant ^ n : ℍ → ℂ) := by
  induction n with
  | zero => exact pow_zero (⇑CuspForm.discriminant : ℍ → ℂ) ▸ Filter.const_boundedAtFilter _ (1 : ℂ)
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul isBoundedAtImInfty_discriminant

private lemma IsBoundedAtImInfty.mul_discPow_mono {f : ℍ → ℂ} {m m' : ℕ} (hm : m ≤ m')
    (h : IsBoundedAtImInfty (f * ⇑CuspForm.discriminant ^ m)) :
    IsBoundedAtImInfty (f * ⇑CuspForm.discriminant ^ m') := by
  have hshape : (f * ⇑CuspForm.discriminant ^ m' : ℍ → ℂ) =
      (f * ⇑CuspForm.discriminant ^ m) * ⇑CuspForm.discriminant ^ (m' - m) := by
    funext τ
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hm]
  rw [hshape]
  exact h.mul (isBoundedAtImInfty_discPow (m' - m))

variable {jf : ℍ → ℂ}
  (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ)
include hjf

private lemma mdiff_jf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jf := by
  have : jf = fun τ => ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ := funext hjf
  rw [this]
  exact (ModularForm.E₄.holo'.pow 3).div CuspForm.discriminant.holo'
    ModularForm.discriminant_ne_zero

private lemma jf_smul (γ : SL(2, ℤ)) (τ : ℍ) : jf (γ • τ) = jf τ := by
  have hγ : (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have h4 := SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ hγ τ
  have hΔ := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ τ
  rw [CuspForm.coe_discriminant] at hΔ
  rw [show (Matrix.SpecialLinearGroup.mapGL ℝ γ) • τ = γ • τ from rfl] at h4 hΔ
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ≠ 0 := denom_ne_zero _ τ
  have hΔ0 : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  rw [hjf, hjf, h4, hΔ, zpow_ofNat, zpow_ofNat]
  field_simp

end JfFacts

section AdjoinFacts

variable {N : ℕ} [NeZero N] {jf : ℍ → ℂ} {fricke : (Fin 2 → ZMod N) → ℍ → ℂ}

omit [NeZero N] in
private lemma map_castRingHom_eq_one {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hγ : γ ∈ CongruenceSubgroup.Gamma N) :
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ :
      Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = 1 := by
  rw [CongruenceSubgroup.Gamma_mem'] at hγ
  rw [hγ, Matrix.SpecialLinearGroup.coe_one]

omit [NeZero N] in
private lemma mdiff_of_mem_adjoin
    (hjmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jf)
    (hfmd : ∀ v : Fin 2 → ZMod N, v ≠ 0 → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fricke v))
    {x : ℍ → ℂ}
    (hx : x ∈ Algebra.adjoin ℂ
      (insert jf {g : ℍ → ℂ | ∃ v : Fin 2 → ZMod N, v ≠ 0 ∧ g = fricke v})) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) x := by
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with rfl | ⟨v, hv, rfl⟩
    · exact hjmd
    · exact hfmd v hv
  | algebraMap r => exact mdifferentiable_const
  | add x y _ _ ihx ihy => exact ihx.add ihy
  | mul x y _ _ ihx ihy => exact ihx.mul ihy

omit [NeZero N] in
private lemma invariant_of_mem_adjoin
    (hjinv : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ), jf (γ • τ) = jf τ)
    (hfslash : ∀ (v : Fin 2 → ZMod N) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ),
      fricke v (γ • τ) = fricke (Matrix.vecMul v
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ :
          Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) τ)
    {x : ℍ → ℂ}
    (hx : x ∈ Algebra.adjoin ℂ
      (insert jf {g : ℍ → ℂ | ∃ v : Fin 2 → ZMod N, v ≠ 0 ∧ g = fricke v}))
    {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hγ : γ ∈ CongruenceSubgroup.Gamma N) (τ : ℍ) :
    x (γ • τ) = x τ := by
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with rfl | ⟨v, hv, rfl⟩
    · exact hjinv γ τ
    · rw [hfslash v γ τ, map_castRingHom_eq_one hγ, Matrix.vecMul_one]
  | algebraMap r => rfl
  | add x y _ _ ihx ihy => simp only [Pi.add_apply, ihx, ihy]
  | mul x y _ _ ihx ihy => simp only [Pi.mul_apply, ihx, ihy]

end AdjoinFacts

section GammaOrbit

variable {N : ℕ} [NeZero N]

private lemma mdiff_comp_smul {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F ∘ (γ • ·)) := by
  have h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F ∣[(0 : ℤ)] γ) := hF.slash 0 _
  have h2 : F ∣[(0 : ℤ)] γ = F ∘ (γ • ·) := by
    funext τ
    simp only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
    rfl
  rwa [h2] at h1

variable (N) in
private def gammaOrbit (F : ℍ → ℂ)
    (hFinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, F ∘ (γ • ·) = F) :
    (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ CongruenceSubgroup.Gamma N) → ℍ → ℂ :=
  Quotient.lift (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ => F ∘ (γ • ·)) (by
    intro γ γ' hrel
    replace hrel : γ⁻¹ * γ' ∈ CongruenceSubgroup.Gamma N :=
      QuotientGroup.leftRel_apply.mp hrel
    have hconj : γ * (γ⁻¹ * γ') * γ⁻¹ ∈ CongruenceSubgroup.Gamma N :=
      (CongruenceSubgroup.Gamma_normal N).conj_mem _ hrel γ
    funext τ
    have h1 := congrFun (hFinv _ hconj) (γ • τ)
    simp only [Function.comp_apply] at h1 ⊢
    rw [← mul_smul, show γ * (γ⁻¹ * γ') * γ⁻¹ * γ = γ' by group] at h1
    exact h1.symm)

omit [NeZero N] in
private lemma gammaOrbit_mk (F : ℍ → ℂ)
    (hFinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, F ∘ (γ • ·) = F)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    gammaOrbit N F hFinv (QuotientGroup.mk γ) = F ∘ (γ • ·) := rfl

omit [NeZero N] in
private lemma gammaOrbit_one (F : ℍ → ℂ)
    (hFinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, F ∘ (γ • ·) = F) :
    gammaOrbit N F hFinv (QuotientGroup.mk 1) = F := by
  rw [gammaOrbit_mk]
  funext τ
  simp [one_smul]

variable (N) in
private def orbitPerm (γ₀ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Equiv.Perm (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ CongruenceSubgroup.Gamma N) where
  toFun := Quotient.map (· * γ₀) (by
    intro x y h
    replace h : x⁻¹ * y ∈ CongruenceSubgroup.Gamma N := QuotientGroup.leftRel_apply.mp h
    refine QuotientGroup.leftRel_apply.mpr ?_
    have := (CongruenceSubgroup.Gamma_normal N).conj_mem _ h γ₀⁻¹
    simpa [mul_assoc, mul_inv_rev] using this)
  invFun := Quotient.map (· * γ₀⁻¹) (by
    intro x y h
    replace h : x⁻¹ * y ∈ CongruenceSubgroup.Gamma N := QuotientGroup.leftRel_apply.mp h
    refine QuotientGroup.leftRel_apply.mpr ?_
    have := (CongruenceSubgroup.Gamma_normal N).conj_mem _ h γ₀
    simpa [mul_assoc, mul_inv_rev] using this)
  left_inv := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H γ => simp [Quotient.map_mk, mul_assoc]
  right_inv := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H γ => simp [Quotient.map_mk, mul_assoc]

omit [NeZero N] in
private lemma orbitPerm_mk (γ₀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    orbitPerm N γ₀ (QuotientGroup.mk γ) = QuotientGroup.mk (γ * γ₀) := rfl

omit [NeZero N] in
private lemma gammaOrbit_perm (F : ℍ → ℂ)
    (hFinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, F ∘ (γ • ·) = F)
    (γ₀ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (q : Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ CongruenceSubgroup.Gamma N) (τ : ℍ) :
    gammaOrbit N F hFinv q (γ₀ • τ) = gammaOrbit N F hFinv (orbitPerm N γ₀ q) τ := by
  induction q using QuotientGroup.induction_on with
  | H γ =>
    rw [orbitPerm_mk, gammaOrbit_mk, gammaOrbit_mk]
    simp only [Function.comp_apply, mul_smul]

end GammaOrbit

section OrbitEngine

variable {I : Type*} [Fintype I] (h : I → ℍ → ℂ) (m : ℕ)

private def orbitCoeff (k : ℕ) : ℍ → ℂ := fun τ => (∏ i, (X - C (h i τ))).coeff k

private theorem orbitCoeff_slash_invariant
    (hperm : ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ∃ σ : Equiv.Perm I, ∀ i τ, h i (γ • τ) = h (σ i) τ)
    (k : ℕ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    orbitCoeff h k ∣[(0 : ℤ)] γ = orbitCoeff h k := by
  obtain ⟨σ, hσ⟩ := hperm γ
  funext τ
  simp only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
  change (∏ i, (X - C (h i (γ • τ)))).coeff k = (∏ i, (X - C (h i τ))).coeff k
  refine congrArg (fun p : Polynomial ℂ => p.coeff k) ?_
  calc ∏ i, (X - C (h i (γ • τ)))
      = ∏ i, (X - C (h (σ i) τ)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hσ i τ]
    _ = ∏ i, (X - C (h i τ)) := Equiv.prod_comp σ (fun i' => X - C (h i' τ))

variable {jf : ℍ → ℂ}

open FrickeOrbit.Aux (mdiff_orbitCoeff_prod bounded_orbitCoeff_prod) in
private theorem exists_poly_j_orbitCoeff
    (hR3 : ∀ (m' : ℕ) (g : ℍ → ℂ), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g →
      (∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, g ∣[(0 : ℤ)] γ = g) →
      IsBoundedAtImInfty (g * ModularForm.discriminant ^ m') →
      ∃ P : Polynomial ℂ, P.natDegree ≤ m' ∧ g = fun τ => P.eval (jf τ))
    (hperm : ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ∃ σ : Equiv.Perm I, ∀ i τ, h i (γ • τ) = h (σ i) τ)
    (hhol : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h i))
    (hbd : ∀ i, IsBoundedAtImInfty (h i * ⇑CuspForm.discriminant ^ m)) (k : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ (Fintype.card I - k) * m ∧
      orbitCoeff h k = fun τ => P.eval (jf τ) := by
  refine hR3 ((Fintype.card I - k) * m) (orbitCoeff h k)
    (mdiff_orbitCoeff_prod h hhol Finset.univ k)
    (orbitCoeff_slash_invariant h hperm k) ?_
  have hb := bounded_orbitCoeff_prod h m hbd Finset.univ k
  rw [Finset.card_univ] at hb
  have hshape : ((orbitCoeff h k * ModularForm.discriminant ^ ((Fintype.card I - k) * m)
      : ℍ → ℂ)) =
      fun τ : ℍ => (∏ i, (X - C (h i τ))).coeff k *
        CuspForm.discriminant τ ^ ((Fintype.card I - k) * m) := by
    funext τ
    simp only [Pi.mul_apply, Pi.pow_apply, orbitCoeff, ← CuspForm.coe_discriminant]
  rw [hshape]
  exact hb

private theorem orbit_integral_over_j
    (hR3 : ∀ (m' : ℕ) (g : ℍ → ℂ), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g →
      (∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, g ∣[(0 : ℤ)] γ = g) →
      IsBoundedAtImInfty (g * ModularForm.discriminant ^ m') →
      ∃ P : Polynomial ℂ, P.natDegree ≤ m' ∧ g = fun τ => P.eval (jf τ))
    (hperm : ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ∃ σ : Equiv.Perm I, ∀ i τ, h i (γ • τ) = h (σ i) τ)
    (hhol : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h i))
    (hbd : ∀ i, IsBoundedAtImInfty (h i * ⇑CuspForm.discriminant ^ m)) :
    ∃ P : ℕ → Polynomial ℂ, (∀ k, (P k).natDegree ≤ (Fintype.card I - k) * m) ∧
      ∀ (i : I) (τ : ℍ), h i τ ^ Fintype.card I +
        ∑ k ∈ Finset.range (Fintype.card I),
          Polynomial.eval (jf τ) (P k) * h i τ ^ k = 0 := by
  choose P hPdeg hP using fun k => exists_poly_j_orbitCoeff h m hR3 hperm hhol hbd k
  refine ⟨P, hPdeg, fun i τ => ?_⟩
  set Q : Polynomial ℂ := ∏ i', (X - C (h i' τ)) with hQ
  have hQmonic : Q.Monic := monic_prod_of_monic _ _ fun i' _ => monic_X_sub_C (h i' τ)
  have hQdeg : Q.natDegree = Fintype.card I := by
    rw [hQ, natDegree_prod_of_monic _ _ (fun i' _ => monic_X_sub_C (h i' τ))]
    simp
  have hroot : Polynomial.eval (h i τ) Q = 0 := by
    rw [hQ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hexp := Polynomial.eval_eq_sum_range' (n := Fintype.card I + 1)
    (by rw [hQdeg]; exact Nat.lt_succ_self _) (h i τ) (p := Q)
  rw [Finset.sum_range_succ] at hexp
  have hlead : Q.coeff (Fintype.card I) = 1 := by
    have := hQmonic.coeff_natDegree
    rwa [hQdeg] at this
  have hcoeffs : ∀ k, Q.coeff k = Polynomial.eval (jf τ) (P k) := by
    intro k
    have := congrFun (hP k) τ
    simpa [orbitCoeff, hQ] using this
  rw [hroot.symm, hexp, hlead, one_mul, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [hcoeffs k]

end OrbitEngine

section HeadThree

private theorem exists_monicRel_j_of_mdifferentiable_levelFraction_of_deps
    (N : ℕ) [NeZero N]
    (L : ℍ → PeriodPair) (hL : ∀ τ : ℍ, (L τ).ω₁ = (τ : ℂ) ∧ (L τ).ω₂ = 1)
    (W : (Fin 2 → ZMod N) → ℍ → ℂ)
    (hW : ∀ (v : Fin 2 → ZMod N) (τ : ℍ), W v τ = ((2 * (Real.pi : ℂ) * Complex.I) ^ 2)⁻¹ *
      PeriodPair.weierstrassP (L τ) ((((v 0).val : ℂ) * (τ : ℂ) + ((v 1).val : ℂ)) / (N : ℂ)))
    (fricke : (Fin 2 → ZMod N) → ℍ → ℂ)
    (hfricke : ∀ (v : Fin 2 → ZMod N) (τ : ℍ), fricke v τ =
      -(ModularForm.E₄ τ * ModularForm.E₆ τ / ModularForm.discriminant τ) / 2592 * W v τ)
    (jf : ℍ → ℂ)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ)
    (hR3 : ∀ (m' : ℕ) (g : ℍ → ℂ), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g →
      (∀ γ : SL(2, ℤ), g ∣[(0 : ℤ)] γ = g) →
      IsBoundedAtImInfty (g * ModularForm.discriminant ^ m') →
      ∃ P : Polynomial ℂ, P.natDegree ≤ m' ∧ g = fun τ => P.eval (jf τ))
    (hR4a : ∀ v : Fin 2 → ZMod N, v ≠ 0 → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fricke v))
    (hR4c : ∀ (v : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (τ : ℍ),
      fricke v (γ • τ) = fricke (Matrix.vecMul v
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ :
          Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) τ)
    {a b F : ℍ → ℂ}
    (ha : a ∈ Algebra.adjoin ℂ
      (insert jf {g : ℍ → ℂ | ∃ v : Fin 2 → ZMod N, v ≠ 0 ∧ g = fricke v}))
    (hb : b ∈ Algebra.adjoin ℂ
      (insert jf {g : ℍ → ℂ | ∃ v : Fin 2 → ZMod N, v ≠ 0 ∧ g = fricke v}))
    (hb0 : b ≠ 0)
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (hFb : F * b = a)
    (hpb : ∀ γ : SL(2, ℤ), ∃ m : ℕ,
      IsBoundedAtImInfty ((F ∘ (γ • ·)) * ModularForm.discriminant ^ m)) :
    ∃ (d : ℕ) (p : Fin d → Polynomial ℂ), ∀ τ : ℍ,
      F τ ^ d + ∑ i : Fin d, (p i).eval (jf τ) * F τ ^ (i : ℕ) = 0 := by
  have _hL := hL
  have _hW := hW
  have _hfricke := hfricke
  classical
  have hbmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) b := mdiff_of_mem_adjoin (mdiff_jf hjf) hR4a hb
  have hainv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ τ : ℍ, a (γ • τ) = a τ := fun γ hγ τ =>
    invariant_of_mem_adjoin (fun γ' τ' => jf_smul hjf γ' τ') hR4c ha hγ τ
  have hbinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ τ : ℍ, b (γ • τ) = b τ := fun γ hγ τ =>
    invariant_of_mem_adjoin (fun γ' τ' => jf_smul hjf γ' τ') hR4c hb hγ τ
  have hFinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, F ∘ (γ • ·) = F := by
    intro γ hγ
    have hdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F ∘ (γ • ·) - F) :=
      (mdiff_comp_smul hF γ).sub hF
    have hprod : (F ∘ (γ • ·) - F) * b = 0 := by
      funext τ
      have h1 : F (γ • τ) * b (γ • τ) = a (γ • τ) := congrFun hFb (γ • τ)
      have h2 : F τ * b τ = a τ := congrFun hFb τ
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply, Function.comp_apply]
      rw [sub_mul, h2]
      rw [show F (γ • τ) * b τ = F (γ • τ) * b (γ • τ) by rw [hbinv γ hγ τ], h1,
        hainv γ hγ τ, sub_self]
    rcases (UpperHalfPlane.mul_eq_zero_iff hdiff hbmd).mp hprod with h | h
    · funext τ
      have := congrFun h τ
      simpa [sub_eq_zero] using this
    · exact absurd h hb0
  have : Fintype (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ CongruenceSubgroup.Gamma N) :=
      Fintype.ofFinite _
  set orb := gammaOrbit N F (fun γ hγ => hFinv γ hγ) with horb
  have hperm : ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ∃ σ : Equiv.Perm (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ CongruenceSubgroup.Gamma N),
        ∀ q τ, orb q (γ • τ) = orb (σ q) τ :=
    fun γ => ⟨orbitPerm N γ, fun q τ => gammaOrbit_perm F _ γ q τ⟩
  have hhol : ∀ q, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (orb q) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H γ => exact mdiff_comp_smul hF γ
  choose mq hmq using fun q : Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ CongruenceSubgroup.Gamma N =>
      hpb q.out
  set M := Finset.univ.sup mq with hM
  have hbd : ∀ q, IsBoundedAtImInfty (orb q * ⇑CuspForm.discriminant ^ M) := by
    intro q
    have hq : orb q = F ∘ (q.out • ·) := by
      conv_lhs => rw [horb, ← Quotient.out_eq q]
      rfl
    have h1 : IsBoundedAtImInfty ((F ∘ (q.out • ·)) * ⇑CuspForm.discriminant ^ mq q) := by
      rw [CuspForm.coe_discriminant]
      exact hmq q
    rw [hq]
    exact IsBoundedAtImInfty.mul_discPow_mono (Finset.le_sup (Finset.mem_univ q)) h1
  obtain ⟨P, -, hP⟩ := orbit_integral_over_j orb M hR3 hperm hhol hbd
  set d := Fintype.card (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ CongruenceSubgroup.Gamma N) with hd
  refine ⟨d, fun i => P (i : ℕ), fun τ => ?_⟩
  have h1 := hP (QuotientGroup.mk 1) τ
  rw [show orb (QuotientGroup.mk 1) = F from gammaOrbit_one F _] at h1
  have h2 : (∑ i : Fin d, (P (i : ℕ)).eval (jf τ) * F τ ^ (i : ℕ))
      = ∑ k ∈ Finset.range d, Polynomial.eval (jf τ) (P k) * F τ ^ k :=
    Fin.sum_univ_eq_sum_range (fun k => Polynomial.eval (jf τ) (P k) * F τ ^ k) d
  rw [h2]
  exact h1

end HeadThree

end Aux

open UpperHalfPlane hiding I in
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm in
open _root_.FrickeFunctions.LevelFractionMonicRel.Aux in
/-- Let `a`, `b` lie in the `ℂ`-algebra generated by `j` and the Fricke functions `f_v`, `v ≠ 0`,
with `b ≠ 0`, and let `F` be holomorphic with `F b = a` such that every translate `(F ∘ (γ •
·)) Δ ^ m` is bounded at `i∞` for some `m`. Then `F` satisfies a monic polynomial equation with
coefficients in `ℂ[j]`. -/
public theorem _root_.ModularForm.exists_monicRel_j_of_mdifferentiable_levelFraction
    (N : ℕ) [NeZero N]
    (L : ℍ → PeriodPair) (hL : ∀ τ : ℍ, (L τ).ω₁ = (τ : ℂ) ∧ (L τ).ω₂ = 1)
    (W : (Fin 2 → ZMod N) → ℍ → ℂ)
    (hW : ∀ (v : Fin 2 → ZMod N) (τ : ℍ), W v τ = ((2 * (Real.pi : ℂ) * Complex.I) ^ 2)⁻¹ *
      PeriodPair.weierstrassP (L τ) ((((v 0).val : ℂ) * (τ : ℂ) + ((v 1).val : ℂ)) / (N : ℂ)))
    (fricke : (Fin 2 → ZMod N) → ℍ → ℂ)
    (hfricke : ∀ (v : Fin 2 → ZMod N) (τ : ℍ), fricke v τ =
      -(ModularForm.E₄ τ * ModularForm.E₆ τ / ModularForm.discriminant τ) / 2592 * W v τ)
    (jf : ℍ → ℂ)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ)
    {a b F : ℍ → ℂ}
    (ha : a ∈ Algebra.adjoin ℂ
      (insert jf {g : ℍ → ℂ | ∃ v : Fin 2 → ZMod N, v ≠ 0 ∧ g = fricke v}))
    (hb : b ∈ Algebra.adjoin ℂ
      (insert jf {g : ℍ → ℂ | ∃ v : Fin 2 → ZMod N, v ≠ 0 ∧ g = fricke v}))
    (hb0 : b ≠ 0)
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (hFb : F * b = a)
    (hpb : ∀ γ : SL(2, ℤ), ∃ m : ℕ,
      IsBoundedAtImInfty ((F ∘ (γ • ·)) * ModularForm.discriminant ^ m)) :
    ∃ (d : ℕ) (p : Fin d → Polynomial ℂ), ∀ τ : ℍ,
      F τ ^ d + ∑ i : Fin d, (p i).eval (jf τ) * F τ ^ (i : ℕ) = 0:= by
  refine exists_monicRel_j_of_mdifferentiable_levelFraction_of_deps N L hL W hW fricke hfricke
      jf hjf ?_ ?_ ?_ ha hb hb0 hF hFb hpb
  · intro m' g hg hinv hbd
    obtain ⟨P, hdeg, heq⟩ := ModularForm.levelOne_hauptmodul_package.1 m' g hg hinv hbd
    refine ⟨P, hdeg, ?_⟩
    rw [show (fun τ : ℍ => P.eval (jf τ))
        = fun τ : ℍ => Polynomial.eval (ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) P from
      funext fun τ => by rw [hjf τ]]
    exact heq
  · intro v hv
    exact ModularForm.mdifferentiable_frickeFunction N L hL W hW fricke hfricke hv
  · intro v γ τ
    exact ModularForm.frickeFunction_smul N L hL W hW fricke hfricke v γ τ

end

end LevelFractionMonicRel

end FrickeFunctions
