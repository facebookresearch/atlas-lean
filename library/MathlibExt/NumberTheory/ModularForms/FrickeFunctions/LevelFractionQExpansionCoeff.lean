/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_WLight_exists_qExpansion_coeff_mem_of_mdifferentiable_levelFraction.lean`
and
`P2M/Sol/S_WLight_exists_qExpansion_coeff_mem_of_mdifferentiable_levelFraction.lean`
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
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.QExpansionHelpers

/-!
# Rational q-expansion coefficients of holomorphic Fricke quotients

This file proves `ℚ(ζ_N)`-rationality of the q-expansions of holomorphic Fricke quotients.
Throughout, `j = E₄³ / Δ` and, for `v : Fin 2 → ZMod N`, the Fricke function is `f_v τ = -(E₄ τ
E₆ τ / Δ τ) / 2592 · (2πi)⁻² ℘_τ((v₀ τ + v₁) / N)`, where `℘_τ` is the Weierstrass function of
the lattice `ℤτ + ℤ`.

## Main statement

* `ModularForm.exists_qExpansion_coeff_mem_of_mdifferentiable_levelFraction`
-/
namespace FrickeFunctions.LevelFractionQExpansionCoeff

noncomputable section

open Complex
open Real
open UpperHalfPlane
open Function
open Filter
open Polynomial
open Real.Polynomial
open scoped Topology Manifold MatrixGroups ModularForm
open FrickeFunctions.QExpansionHelpers

namespace Aux

section KPoleAlgebra

open ModularForm

variable {N : ℕ}

private lemma kPole_jf (K : IntermediateField ℚ ℂ) [NeZero N] {jf : ℍ → ℂ}
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) :
    KPole K N jf := by
  have hshape : (jf * ⇑CuspForm.discriminant ^ 1 : ℍ → ℂ) = ⇑(ModularForm.E₄.pow 3) := by
    funext τ
    rw [congrFun (ModularForm.coe_pow ModularForm.E₄ 3) τ, Pi.pow_apply]
    simp only [Pi.mul_apply, pow_one, hjf τ]
    rw [congrFun CuspForm.coe_discriminant τ]
    exact div_mul_cancel₀ _ (ModularForm.discriminant_ne_zero τ)
  have hhol3 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (⇑(ModularForm.E₄.pow 3) : ℍ → ℂ) :=
    (ModularForm.E₄.pow 3).holo'
  have hbd3 : IsBoundedAtImInfty (⇑(ModularForm.E₄.pow 3) : ℍ → ℂ) :=
    ModularFormClass.bdd_at_infty (ModularForm.E₄.pow 3)
  have hper3 : Function.Periodic ((⇑(ModularForm.E₄.pow 3) : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex (ModularForm.E₄.pow 3)
      one_mem_strictPeriods_SL
  have hjmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jf := by
    have : jf = fun τ => ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ := funext hjf
    rw [this]
    exact (ModularForm.E₄.holo'.pow 3).div CuspForm.discriminant.holo'
      ModularForm.discriminant_ne_zero
  refine ⟨hjmd, 1, ?_, ?_, ?_⟩
  · rw [hshape]
    simpa using hper3.nat_mul N
  · rw [hshape]
    exact hbd3
  · intro n
    rw [hshape, qExpansion_coeff_width (⇑(ModularForm.E₄.pow 3) : ℍ → ℂ) (NeZero.ne N)
      hper3 hhol3 hbd3]
    split
    · have he : qExpansion 1 (⇑(ModularForm.E₄.pow 3) : ℍ → ℂ) =
          (qExpansion 1 ModularForm.E₄) ^ 3 :=
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL ModularForm.E₄ 3
      rw [he]
      obtain ⟨q, hq⟩ := ratCoeff_pow (ratCoeff_E (k := 4) (by norm_num) (by decide)) 3 (n / N)
      rw [hq]
      exact SubfieldClass.ratCast_mem K q
    · exact zero_mem _

end KPoleAlgebra

section HeadTwo

open ModularForm

variable {N : ℕ}

private lemma analyticOnNhd_comp_ofComplex {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet

private theorem mdifferentiable_eq_zero_or_eq_zero_of_mul_eq_zero {f g : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hfg : f * g = 0) : f = 0 ∨ g = 0 := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf hg
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_upperHalfPlaneSet
  have key := AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (hf.analyticOnNhd hU)
    (hg.analyticOnNhd hU) (fun z hz ↦ by
      have := congrFun hfg (ofComplex z)
      simpa using this) (convex_halfSpace_im_gt 0).isPreconnected
  rcases key with k | k
  · left; funext τ; simpa [ofComplex_apply] using k (τ : ℂ) τ.im_pos
  · right; funext τ; simpa [ofComplex_apply] using k (τ : ℂ) τ.im_pos

private lemma jf_smul {jf : ℍ → ℂ}
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ) : jf (γ • τ) = jf τ := by
  have hγ : (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have h4 := SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ hγ τ
  have hΔ := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ τ
  rw [CuspForm.coe_discriminant] at hΔ
  rw [show (Matrix.SpecialLinearGroup.mapGL ℝ γ) • τ = γ • τ from rfl] at h4 hΔ
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ≠ 0 := denom_ne_zero _ τ
  have hΔ0 : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  rw [hjf, hjf, h4, hΔ, zpow_ofNat, zpow_ofNat]
  field_simp

private lemma map_castRingHom_eq_one {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hγ : γ ∈ CongruenceSubgroup.Gamma N) :
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ :
      Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = 1 := by
  rw [CongruenceSubgroup.Gamma_mem'] at hγ
  rw [hγ, Matrix.SpecialLinearGroup.coe_one]

private def precompSmul (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (ℍ → ℂ) →ₐ[ℂ] (ℍ → ℂ) where
  toFun f := f ∘ (γ • ·)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- For `N ≠ 0`, the functions `f : ℍ → ℂ` with `KPole K N f` form a `K`-subalgebra of
`ℍ → ℂ`. -/
private def kPoleSubalgebra (K : IntermediateField ℚ ℂ) (N : ℕ) [NeZero N] :
    Subalgebra ↥K (ℍ → ℂ) where
  carrier := {f | KPole K N f}
  mul_mem' := KPole.mul
  add_mem' := KPole.add
  algebraMap_mem' := kPole_algebraMap

private lemma KPole.pow {K : IntermediateField ℚ ℂ} [NeZero N] {g : ℍ → ℂ}
    (hg : KPole K N g) (e : ℕ) : KPole K N (g ^ e) :=
  pow_mem (show g ∈ kPoleSubalgebra K N from hg) e

private lemma KPole.finsetSum {K : IntermediateField ℚ ℂ} [NeZero N] {ι : Type*}
    (s : Finset ι) {f : ι → ℍ → ℂ} (hf : ∀ i ∈ s, KPole K N (f i)) :
    KPole K N (∑ i ∈ s, f i) :=
  Subalgebra.sum_mem (kPoleSubalgebra K N) hf

private lemma KPole.finsetProd {K : IntermediateField ℚ ℂ} [NeZero N] {ι : Type*}
    (s : Finset ι) {f : ι → ℍ → ℂ} (hf : ∀ i ∈ s, KPole K N (f i)) :
    KPole K N (∏ i ∈ s, f i) :=
  Subalgebra.prod_mem (kPoleSubalgebra K N) hf

private lemma kPole_polyEval {K : IntermediateField ℚ ℂ} [NeZero N] {g : ℍ → ℂ}
    (hg : KPole K N g) {P : Polynomial ℂ} (hP : ∀ n, P.coeff n ∈ K) :
    KPole K N (fun τ => P.eval (g τ)) := by
  classical
  have hfun : (fun τ => P.eval (g τ)) =
      ∑ e ∈ P.support, (fun τ => P.coeff e * g τ ^ e) := by
    funext τ
    rw [Finset.sum_apply, Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [hfun]
  refine KPole.finsetSum _ fun e _ => ?_
  have hconst : KPole K N (algebraMap ↥K (ℍ → ℂ) ⟨P.coeff e, hP e⟩) := kPole_algebraMap _
  have := hconst.mul (KPole.pow hg e)
  have hshape : algebraMap ↥K (ℍ → ℂ) ⟨P.coeff e, hP e⟩ * g ^ e =
      fun τ => P.coeff e * g τ ^ e := by
    funext τ
    simp only [Pi.mul_apply, Pi.pow_apply]
    rfl
  rwa [hshape] at this

private lemma kPole_aeval {K : IntermediateField ℚ ℂ} [NeZero N] {σ : Type*}
    {gen : σ → ℍ → ℂ} (hgen : ∀ i, KPole K N (gen i))
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ K) :
    KPole K N (MvPolynomial.aeval gen P) := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine KPole.finsetSum _ fun d _ => ?_
  have hconst : KPole K N ((algebraMap ℂ (ℍ → ℂ)) (P.coeff d)) := by
    have h1 : (algebraMap ℂ (ℍ → ℂ)) (P.coeff d) =
        algebraMap ↥K (ℍ → ℂ) ⟨P.coeff d, hP d⟩ := rfl
    rw [h1]
    exact kPole_algebraMap _
  exact hconst.mul (KPole.finsetProd _ fun i _ => KPole.pow (hgen i) (d i))

private theorem exists_qExpansion_coeff_mem_of_mdifferentiable_levelFraction_of_deps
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
    (K : IntermediateField ℚ ℂ)
    (hK : K = IntermediateField.adjoin ℚ
      {Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))})
    (hR2 : ∀ v : Fin 2 → ZMod N, v ≠ 0 → ∃ m : ℕ,
      Function.Periodic ((fricke v * ModularForm.discriminant ^ m) ∘ UpperHalfPlane.ofComplex) N ∧
      IsBoundedAtImInfty (fricke v * ModularForm.discriminant ^ m) ∧
      ∀ n : ℕ, (UpperHalfPlane.qExpansion N (fricke v * ModularForm.discriminant ^ m)).coeff n ∈ K)
    (hR4a : ∀ v : Fin 2 → ZMod N, v ≠ 0 → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fricke v))
    (hR4c : ∀ (v : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (τ : ℍ),
      fricke v (γ • τ) = fricke (Matrix.vecMul v
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ :
          Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) τ)
    {G : ℍ → ℂ} (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (P Q : MvPolynomial (Option {v : Fin 2 → ZMod N // v ≠ 0}) ℂ)
    (hPK : ∀ m, P.coeff m ∈ K) (hQK : ∀ m, Q.coeff m ∈ K)
    (hQ0 : MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
      o.elim jf fun v => fricke v.1) Q ≠ 0)
    (hGQ : G * MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
        o.elim jf fun v => fricke v.1) Q =
      MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
        o.elim jf fun v => fricke v.1) P)
    (hint : ∃ (d : ℕ) (p : Fin d → Polynomial ℂ), (∀ (i : Fin d) (n : ℕ), (p i).coeff n ∈ K) ∧
      ∀ τ : ℍ, G τ ^ d + ∑ i : Fin d, (p i).eval (jf τ) * G τ ^ (i : ℕ) = 0) :
    ∃ m : ℕ, Function.Periodic ((G * ModularForm.discriminant ^ m) ∘ UpperHalfPlane.ofComplex) N ∧
      IsBoundedAtImInfty (G * ModularForm.discriminant ^ m) ∧
      ∀ n : ℕ, (UpperHalfPlane.qExpansion N (G * ModularForm.discriminant ^ m)).coeff n ∈ K := by
  classical
  have _hL := hL
  have _hW := hW
  have _hfricke := hfricke
  have _hK := hK
  rw [show (ModularForm.discriminant : ℍ → ℂ) = ⇑CuspForm.discriminant from
    CuspForm.coe_discriminant.symm]
  simp only [show (ModularForm.discriminant : ℍ → ℂ) = ⇑CuspForm.discriminant from
    CuspForm.coe_discriminant.symm] at hR2
  set gen : Option {v : Fin 2 → ZMod N // v ≠ 0} → ℍ → ℂ :=
    fun o => o.elim jf fun v => fricke v.1 with hgen_def
  have hgenKP : ∀ o, KPole K N (gen o) := by
    intro o
    cases o with
    | none => exact kPole_jf K hjf
    | some v =>
      obtain ⟨m, hper, hbd, hmem⟩ := hR2 v.1 v.2
      exact ⟨hR4a v.1 v.2, m, hper, hbd, hmem⟩
  set Ptil : ℍ → ℂ := MvPolynomial.aeval gen P with hPtil_def
  set Qtil : ℍ → ℂ := MvPolynomial.aeval gen Q with hQtil_def
  have hPKP : KPole K N Ptil := kPole_aeval hgenKP hPK
  have hQKP : KPole K N Qtil := kPole_aeval hgenKP hQK
  obtain ⟨hPmd, mP, hPat⟩ := hPKP
  obtain ⟨hQmd, mQ, hQat⟩ := hQKP
  have hgen_inv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ o, gen o ∘ (γ • ·) = gen o := by
    intro γ hγ o
    cases o with
    | none =>
      funext τ
      exact jf_smul hjf γ τ
    | some v =>
      funext τ
      change fricke v.1 (γ • τ) = fricke v.1 τ
      rw [hR4c v.1 γ τ, map_castRingHom_eq_one hγ, Matrix.vecMul_one]
  have haeval_inv : ∀ γ ∈ CongruenceSubgroup.Gamma N,
      ∀ R : MvPolynomial (Option {v : Fin 2 → ZMod N // v ≠ 0}) ℂ,
        MvPolynomial.aeval gen R ∘ (γ • ·) = MvPolynomial.aeval gen R := by
    intro γ hγ R
    have h1 : MvPolynomial.aeval gen R ∘ (γ • ·) = precompSmul γ (MvPolynomial.aeval gen R) := rfl
    rw [h1, MvPolynomial.comp_aeval_apply]
    have hfam : (fun i => precompSmul γ (gen i)) = gen :=
      funext fun o => hgen_inv γ hγ o
    rw [hfam]
  have hGinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, G ∘ (γ • ·) = G := by
    intro γ hγ
    have hdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G ∘ (γ • ·) - G) := by
      refine MDifferentiable.sub ?_ hG
      have h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G ∣[(0 : ℤ)] γ) := hG.slash 0 _
      have h2 : G ∣[(0 : ℤ)] γ = G ∘ (γ • ·) := by
        funext τ
        simp only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
        rfl
      rwa [h2] at h1
    have hprod : (G ∘ (γ • ·) - G) * Qtil = 0 := by
      funext τ
      have h1 : G (γ • τ) * Qtil (γ • τ) = Ptil (γ • τ) := congrFun hGQ (γ • τ)
      have h2 : G τ * Qtil τ = Ptil τ := congrFun hGQ τ
      have hQγ : Qtil (γ • τ) = Qtil τ := congrFun (haeval_inv γ hγ Q) τ
      have hPγ : Ptil (γ • τ) = Ptil τ := congrFun (haeval_inv γ hγ P) τ
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply, Function.comp_apply]
      rw [sub_mul, h2]
      rw [show G (γ • τ) * Qtil τ = G (γ • τ) * Qtil (γ • τ) by rw [hQγ], h1, hPγ, sub_self]
    rcases mdifferentiable_eq_zero_or_eq_zero_of_mul_eq_zero hdiff hQmd hprod with h | h
    · funext τ
      have := congrFun h τ
      simpa [sub_eq_zero] using this
    · exact absurd h hQ0
  have hGper : Function.Periodic (G ∘ ofComplex) N := by
    have hT : ModularGroup.T ^ (N : ℤ) ∈ CongruenceSubgroup.Gamma N := by
      have := CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma N N (dvd_refl _)
      rwa [Int.natAbs_natCast] at this
    intro w
    by_cases hw : 0 < Complex.im w
    · have hw' : 0 < Complex.im (w + N) := by simpa using hw
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw',
        ofComplex_apply_of_im_pos hw]
      have := congrFun (hGinv _ hT) ⟨w, hw⟩
      simp only [Function.comp_apply] at this
      rw [UpperHalfPlane.modular_T_zpow_smul] at this
      rw [← this]
      congr 1
      apply UpperHalfPlane.ext
      simp [UpperHalfPlane.coe_vadd, add_comm]
    · have hw0 : Complex.im w ≤ 0 := not_lt.mp hw
      have hw' : Complex.im (w + N) ≤ 0 := by simpa using hw0
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw',
        ofComplex_apply_of_im_nonpos hw0]
  obtain ⟨d, p, hpK, hprel⟩ := hint
  have hcKP : ∀ i : Fin d, KPole K N (fun τ => (p i).eval (jf τ)) := fun i =>
    kPole_polyEval (kPole_jf K hjf) (hpK i)
  choose mc hmc using fun i : Fin d => (hcKP i).2
  set M₀ : ℕ := 1 + Finset.univ.sup mc with hM₀_def
  have hbdG : IsBoundedAtImInfty (G * ⇑CuspForm.discriminant ^ M₀) := by
    refine isBoundedAtImInfty_of_monicRel
      (c := fun n => if hn : n < d then
        (fun τ => (p ⟨n, hn⟩).eval (jf τ)) * ⇑CuspForm.discriminant ^ (M₀ * (d - n)) else 0)
      (d := d) ?_ ?_
    · intro n hn
      simp only [dite_eq_left hn]
      have h1 : IsBoundedAtImInfty ((fun τ => (p ⟨n, hn⟩).eval (jf τ)) *
          ⇑CuspForm.discriminant ^ mc ⟨n, hn⟩) := (hmc ⟨n, hn⟩).2.1
      refine IsBoundedAtImInfty.mul_discPow_mono ?_ h1
      calc mc ⟨n, hn⟩ ≤ Finset.univ.sup mc := Finset.le_sup (Finset.mem_univ _)
        _ ≤ M₀ * 1 := by omega
        _ ≤ M₀ * (d - n) := by
            have : 1 ≤ d - n := by omega
            exact Nat.mul_le_mul_left M₀ this
    · intro τ
      have h0 := hprel τ
      have hΔ : CuspForm.discriminant τ ≠ 0 := by
        rw [congrFun CuspForm.coe_discriminant τ]
        exact ModularForm.discriminant_ne_zero τ
      have hkey : (G τ * CuspForm.discriminant τ ^ M₀) ^ d
          + ∑ n ∈ Finset.range d, ((if hn : n < d then
              ((fun τ' => (p ⟨n, hn⟩).eval (jf τ')) * ⇑CuspForm.discriminant ^ (M₀ * (d - n)))
            else 0) τ) * (G τ * CuspForm.discriminant τ ^ M₀) ^ n
          = CuspForm.discriminant τ ^ (M₀ * d) *
            (G τ ^ d + ∑ i : Fin d, (p i).eval (jf τ) * G τ ^ (i : ℕ)) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · rw [mul_pow, ← pow_mul]
          ring
        · rw [← Fin.sum_univ_eq_sum_range (fun n => ((if hn : n < d then
              ((fun τ' => (p ⟨n, hn⟩).eval (jf τ')) *
                ⇑CuspForm.discriminant ^ (M₀ * (d - n)))
            else 0) τ) * (G τ * CuspForm.discriminant τ ^ M₀) ^ n) d]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dite_eq_left i.isLt]
          simp only [Pi.mul_apply, Pi.pow_apply]
          rw [mul_pow, ← pow_mul]
          have hexp : M₀ * (d - (i : ℕ)) + M₀ * (i : ℕ) = M₀ * d := by
            rw [← Nat.mul_add, Nat.sub_add_cancel i.isLt.le]
          calc (p i).eval (jf τ) * CuspForm.discriminant τ ^ (M₀ * (d - (i : ℕ))) *
                (G τ ^ (i : ℕ) * CuspForm.discriminant τ ^ (M₀ * (i : ℕ)))
              = CuspForm.discriminant τ ^ (M₀ * (d - (i : ℕ)) + M₀ * (i : ℕ)) *
                ((p i).eval (jf τ) * G τ ^ (i : ℕ)) := by ring
            _ = CuspForm.discriminant τ ^ (M₀ * d) *
                ((p i).eval (jf τ) * G τ ^ (i : ℕ)) := by rw [hexp]
      simp only [Pi.mul_apply, Pi.pow_apply]
      rw [hkey, h0, mul_zero]
  set M : ℕ := M₀ + mP with hM_def
  have hbdGM : IsBoundedAtImInfty (G * ⇑CuspForm.discriminant ^ M) :=
    IsBoundedAtImInfty.mul_discPow_mono (by omega) hbdG
  have hperGM : Function.Periodic ((G * ⇑CuspForm.discriminant ^ M) ∘ ofComplex) N :=
    hGper.mul (periodic_discPow_comp_ofComplex M N)
  refine ⟨M, hperGM, hbdGM, ?_⟩
  have hPat' : ∀ n : ℕ, (qExpansion N (Ptil * ⇑CuspForm.discriminant ^ (mQ + M))).coeff n ∈ K :=
    (hPat.pad hPmd (by omega)).2.2
  obtain ⟨hQper, hQbd, hQmem⟩ := hQat
  have hprod : (Qtil * ⇑CuspForm.discriminant ^ mQ) * (G * ⇑CuspForm.discriminant ^ M)
      = Ptil * ⇑CuspForm.discriminant ^ (mQ + M) := by
    funext τ
    have h2 : G τ * Qtil τ = Ptil τ := congrFun hGQ τ
    simp only [Pi.mul_apply, Pi.pow_apply, pow_add]
    calc Qtil τ * CuspForm.discriminant τ ^ mQ * (G τ * CuspForm.discriminant τ ^ M)
        = G τ * Qtil τ * (CuspForm.discriminant τ ^ mQ * CuspForm.discriminant τ ^ M) := by ring
      _ = Ptil τ * (CuspForm.discriminant τ ^ mQ * CuspForm.discriminant τ ^ M) := by rw [h2]
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hqmul : qExpansion N (Qtil * ⇑CuspForm.discriminant ^ mQ) *
      qExpansion N (G * ⇑CuspForm.discriminant ^ M)
        = qExpansion N (Ptil * ⇑CuspForm.discriminant ^ (mQ + M)) := by
    rw [← qExpansion_mul (analyticAt_cuspFunction_zero hN' hQper (mdiff_mul_discPow hQmd mQ) hQbd)
      (analyticAt_cuspFunction_zero hN' hperGM (mdiff_mul_discPow hG M) hbdGM), hprod]
  have hg_ne : qExpansion N (Qtil * ⇑CuspForm.discriminant ^ mQ) ≠ 0 := by
    rw [ne_eq, qExpansion_eq_zero_iff hN' hQper (mdiff_mul_discPow hQmd mQ) hQbd]
    intro h0
    refine hQ0 ?_
    funext τ
    have hτ := congrFun h0 τ
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at hτ
    have hΔ : CuspForm.discriminant τ ≠ 0 := by
      rw [congrFun CuspForm.coe_discriminant τ]
      exact ModularForm.discriminant_ne_zero τ
    exact (mul_eq_zero.mp hτ).resolve_right (pow_ne_zero mQ hΔ)
  exact fun n ↦ powerSeries_coeff_mem_of_mul_eq' K.toSubfield hqmul hg_ne
    (fun n' ↦ hQmem n') (fun n' ↦ hPat' n') n

end HeadTwo

end Aux

open _root_.FrickeFunctions.LevelFractionQExpansionCoeff.Aux in
/-- Let `K = ℚ(ζ_N)`, let `P`, `Q` be complex polynomials in `j` and the Fricke functions with
coefficients in `K` and `Q ≠ 0` after evaluation, and let `G` be holomorphic with `G Q = P`
after evaluation and satisfying a monic equation over `K[j]`. Then for some `m`, `G Δ ^ m` is
`N`-periodic, bounded at `i∞`, and has width-`N` q-coefficients in `K`. -/
public theorem _root_.ModularForm.exists_qExpansion_coeff_mem_of_mdifferentiable_levelFraction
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
    (K : IntermediateField ℚ ℂ)
    (hK : K = IntermediateField.adjoin ℚ
      {Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))})
    {G : ℍ → ℂ} (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (P Q : MvPolynomial (Option {v : Fin 2 → ZMod N // v ≠ 0}) ℂ)
    (hPK : ∀ m, P.coeff m ∈ K) (hQK : ∀ m, Q.coeff m ∈ K)
    (hQ0 : MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
      o.elim jf fun v => fricke v.1) Q ≠ 0)
    (hGQ : G * MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
        o.elim jf fun v => fricke v.1) Q =
      MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
        o.elim jf fun v => fricke v.1) P)
    (hint : ∃ (d : ℕ) (p : Fin d → Polynomial ℂ), (∀ (i : Fin d) (n : ℕ), (p i).coeff n ∈ K) ∧
      ∀ τ : ℍ, G τ ^ d + ∑ i : Fin d, (p i).eval (jf τ) * G τ ^ (i : ℕ) = 0) :
    ∃ m : ℕ, Function.Periodic ((G * ModularForm.discriminant ^ m) ∘ UpperHalfPlane.ofComplex) N ∧
      IsBoundedAtImInfty (G * ModularForm.discriminant ^ m) ∧
      ∀ n : ℕ, (UpperHalfPlane.qExpansion N (G * ModularForm.discriminant ^ m)).coeff n ∈ K := by
  subst hK
  refine Aux.exists_qExpansion_coeff_mem_of_mdifferentiable_levelFraction_of_deps
    N L hL W hW fricke hfricke jf hjf _ rfl ?_ ?_ ?_ hG P Q hPK hQK hQ0 hGQ hint
  · intro v hv
    refine ⟨1, ?_, ?_, ?_⟩ <;> rw [pow_one]
    · exact ModularForm.periodic_frickeFunction_mul_discriminant N L hL W hW fricke hfricke hv
    · exact ModularForm.isBoundedAtImInfty_frickeFunction_mul_discriminant N L hL W hW fricke
        hfricke hv
    · exact ModularForm.qExpansion_coeff_frickeFunction_mul_discriminant_mem N L hL W hW fricke
        hfricke hv
  · exact fun v hv => ModularForm.mdifferentiable_frickeFunction N L hL W hW fricke hfricke hv
  · exact fun v γ τ => ModularForm.frickeFunction_smul N L hL W hW fricke hfricke v γ τ

end

end LevelFractionQExpansionCoeff

end FrickeFunctions
