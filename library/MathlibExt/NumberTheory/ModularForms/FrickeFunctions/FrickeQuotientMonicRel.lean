/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_WLight_exists_monicRel_j_K_of_mdifferentiable_frickeQuotient.lean`
and
`P2M/Sol/S_WLight_exists_monicRel_j_K_of_mdifferentiable_frickeQuotient.lean`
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
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.FrickeModularity
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.FrickeOrbit
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.LevelFractionMonicRel
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.QExpansionHelpers
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.QExpansionLinearIndependent

/-!
# Integrality over `K[j]` of holomorphic Fricke quotients

This file shows that holomorphic quotients of Fricke polynomials over `ℚ(ζ_N)` are integral
over `ℚ(ζ_N)[j]`. Throughout, `j = E₄³ / Δ` and, for `v : Fin 2 → ZMod N`, the Fricke function
is `f_v τ = -(E₄ τ E₆ τ / Δ τ) / 2592 · (2πi)⁻² ℘_τ((v₀ τ + v₁) / N)`, where `℘_τ` is the
Weierstrass function of the lattice `ℤτ + ℤ`.

## Main statement

* `ModularForm.exists_monicRel_j_K_of_mdifferentiable_frickeQuotient`
-/
namespace FrickeFunctions.FrickeQuotientMonicRel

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
open Aux

section GlueBFold

open ModularForm

namespace R8cGlue

section Kit

variable {N : ℕ}

private lemma jf_smul {jf : ℍ → ℂ} (hjf : ∀ τ : ℍ,
    jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ)
    (γ : SL(2, ℤ)) (τ : ℍ) : jf (γ • τ) = jf τ := by
  have hγ : (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have h4 := SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ hγ τ
  have hΔ := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ τ
  rw [CuspForm.coe_discriminant] at hΔ
  rw [show (Matrix.SpecialLinearGroup.mapGL ℝ γ) • τ = γ • τ from rfl] at h4 hΔ
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ≠ 0 := denom_ne_zero _ τ
  have hΔ0 : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  rw [hjf, hjf, h4, hΔ, zpow_ofNat, zpow_ofNat]
  field_simp

variable (jf : ℍ → ℂ) (fricke : (Fin 2 → ZMod N) → ℍ → ℂ)

private def gen : Option {v : Fin 2 → ZMod N // v ≠ 0} → ℍ → ℂ :=
  fun o => o.elim jf fun v => fricke v.1

variable {jf fricke}

private def genPerm (γ : SL(2, ℤ)) :
    Option {v : Fin 2 → ZMod N // v ≠ 0} → Option {v : Fin 2 → ZMod N // v ≠ 0} :=
  Option.map fun v => ⟨Matrix.vecMul v.1
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ :
      Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)), by
    intro h
    apply v.2
    have := congrArg (fun w => Matrix.vecMul w
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ⁻¹ :
        Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) h
    simp only [Matrix.zero_vecMul, Matrix.vecMul_vecMul] at this
    rwa [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one] at this⟩

private lemma aeval_gen_comp_smul {R : Type*} [CommSemiring R] [Algebra R ℂ]
    (hjinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), jf (γ • τ) = jf τ)
    (hfslash : ∀ (v : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (τ : ℍ),
      fricke v (γ • τ) = fricke (Matrix.vecMul v
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ :
          Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) τ)
    (γ : SL(2, ℤ)) (P : MvPolynomial (Option {v : Fin 2 → ZMod N // v ≠ 0}) R) :
    (MvPolynomial.aeval (gen jf fricke) P : ℍ → ℂ) ∘ (γ • ·) =
      MvPolynomial.aeval (gen jf fricke) (MvPolynomial.rename (genPerm γ) P) := by
  let Cγ : (ℍ → ℂ) →ₐ[R] (ℍ → ℂ) :=
    { toFun := fun F => F ∘ (γ • ·)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun r => by
        funext τ
        simp only [Function.comp_apply, Pi.algebraMap_apply] }
  have h1 : (MvPolynomial.aeval (gen jf fricke) P : ℍ → ℂ) ∘ (γ • ·) =
      Cγ (MvPolynomial.aeval (gen jf fricke) P) := rfl
  have h2 : (fun o => Cγ (gen jf fricke o)) = gen jf fricke ∘ genPerm γ := by
    funext o
    cases o with
    | none => funext τ; exact hjinv γ τ
    | some v => funext τ; exact hfslash v.1 γ τ
  rw [MvPolynomial.aeval_rename, h1, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, h2]

private lemma mem_adjoin_gen_iff {R : Type*} [CommRing R] [Algebra R ℂ] {x : ℍ → ℂ} :
    x ∈ Algebra.adjoin R (Set.range (gen jf fricke)) ↔
      ∃ P : MvPolynomial (Option {v : Fin 2 → ZMod N // v ≠ 0}) R,
        MvPolynomial.aeval (gen jf fricke) P = x := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]

end Kit

section Analysis

variable {N : ℕ}

private lemma exists_qParam_pow_le [NeZero N] {Q : ℍ → ℂ} (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Q)
    (hper : Function.Periodic (Q ∘ ofComplex) N) (hbd : IsBoundedAtImInfty Q) (hQ0 : Q ≠ 0) :
    ∃ (r : ℕ) (C A : ℝ), 0 < C ∧
      ∀ τ : ℍ, A ≤ τ.im → C * ‖Function.Periodic.qParam N τ‖ ^ r ≤ ‖Q τ‖ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hg : AnalyticAt ℂ (cuspFunction N Q) 0 := analyticAt_cuspFunction_zero hN hper hhol hbd
  have hq : Tendsto (fun τ : ℍ => Function.Periodic.qParam N τ) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty hN
  have heq : ∀ τ : ℍ, cuspFunction N Q (Function.Periodic.qParam N τ) = Q τ := fun τ =>
    eq_cuspFunction τ hN.ne' hper
  by_cases h0 : ∀ᶠ z in 𝓝 (0 : ℂ), cuspFunction N Q z = 0
  · rw [← analyticOrderAt_eq_top, analyticOrderAt_eq_qExpansion_order hN hper hhol hbd,
      PowerSeries.order_eq_top, qExpansion_eq_zero_iff hN hper hhol hbd] at h0
    exact absurd h0 hQ0
  · obtain ⟨r, u, hu, hu0, hfe⟩ := hg.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h0
    have hpos : 0 < ‖u 0‖ / 2 := by positivity
    have hu_lb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u 0‖ / 2 ≤ ‖u z‖ := by
      have ht : Tendsto (fun z => ‖u z‖) (𝓝 0) (𝓝 ‖u 0‖) := hu.continuousAt.norm
      exact (ht.eventually_const_lt (half_lt_self (norm_pos_iff.mpr hu0))).mono fun z hz => hz.le
    have hloc : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u 0‖ / 2 * ‖z‖ ^ r ≤ ‖cuspFunction N Q z‖ := by
      filter_upwards [hfe, hu_lb] with z hz hz'
      rw [hz, sub_zero, norm_smul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left hz' (pow_nonneg (norm_nonneg _) _)
    have hev : ∀ᶠ τ : ℍ in atImInfty,
        ‖u 0‖ / 2 * ‖Function.Periodic.qParam N τ‖ ^ r ≤ ‖Q τ‖ :=
      (hq.eventually hloc).mono fun τ hτ => by rwa [heq τ] at hτ
    rw [Filter.Eventually, atImInfty_mem] at hev
    obtain ⟨A, hA⟩ := hev
    exact ⟨r, ‖u 0‖ / 2, A, hpos, fun τ hτ => hA τ hτ⟩

private lemma map_T_pow_eq_one :
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (ModularGroup.T ^ (N : ℤ)) :
      Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = 1 := by
  rw [Matrix.SpecialLinearGroup.map_apply_coe, ModularGroup.coe_T_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma periodic_comp_ofComplex_of_T {x : ℍ → ℂ}
    (h : ∀ τ : ℍ, x (ModularGroup.T ^ (N : ℤ) • τ) = x τ) :
    Function.Periodic (x ∘ ofComplex) N := by
  intro w
  by_cases! hw : 0 < im w
  · have hw' : 0 < im (w + N) := by simpa using hw
    simp only [comp_apply, ofComplex_apply_of_im_pos hw', ofComplex_apply_of_im_pos hw]
    rw [← h ⟨w, hw⟩]
    congr 1
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
    push_cast
    ring
  · have hw' : im (w + N) ≤ 0 := by simpa using hw
    simp [ofComplex_apply_of_im_nonpos hw', ofComplex_apply_of_im_nonpos hw]

end Analysis

section Quotient

variable {N : ℕ} [NeZero N] {jf : ℍ → ℂ} {fricke : (Fin 2 → ZMod N) → ℍ → ℂ}

private structure GenData (jf : ℍ → ℂ) (fricke : (Fin 2 → ZMod N) → ℍ → ℂ) : Prop where
  jmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jf
  jbd : ∃ m : ℕ, IsBoundedAtImInfty (jf * ⇑CuspForm.discriminant ^ m)
  fmd : ∀ v : Fin 2 → ZMod N, v ≠ 0 → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fricke v)
  fbd : ∀ v : Fin 2 → ZMod N, v ≠ 0 →
    ∃ m : ℕ, IsBoundedAtImInfty (fricke v * ⇑CuspForm.discriminant ^ m)
  jinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), jf (γ • τ) = jf τ
  fslash : ∀ (v : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (τ : ℍ),
    fricke v (γ • τ) = fricke (Matrix.vecMul v
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ :
        Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) τ

omit [NeZero N] in
private lemma adjoin_props (hg : GenData jf fricke) {x : ℍ → ℂ}
    (hx : x ∈ Algebra.adjoin ℂ (Set.range (gen jf fricke))) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) x ∧
      (∃ m : ℕ, IsBoundedAtImInfty (x * ⇑CuspForm.discriminant ^ m)) ∧
      ∀ τ : ℍ, x (ModularGroup.T ^ (N : ℤ) • τ) = x τ := by
  induction hx using Algebra.adjoin_induction with
  | mem g hg' =>
    obtain ⟨o, rfl⟩ := hg'
    cases o with
    | none => exact ⟨hg.jmd, hg.jbd, fun τ => hg.jinv _ τ⟩
    | some v =>
      refine ⟨hg.fmd v.1 v.2, hg.fbd v.1 v.2, fun τ => ?_⟩
      change fricke v.1 _ = fricke v.1 τ
      rw [hg.fslash, map_T_pow_eq_one, Matrix.vecMul_one]
  | algebraMap c =>
    refine ⟨mdifferentiable_const, ⟨0, ?_⟩, fun τ => rfl⟩
    rw [pow_zero, mul_one]
    exact Filter.const_boundedAtFilter atImInfty c
  | add x y _ _ ihx ihy =>
    obtain ⟨hxm, ⟨m, hm⟩, hxT⟩ := ihx
    obtain ⟨hym, ⟨n, hn⟩, hyT⟩ := ihy
    refine ⟨hxm.add hym, ⟨max m n, ?_⟩, fun τ => by simp only [Pi.add_apply, hxT, hyT]⟩
    rw [add_mul]
    exact (IsBoundedAtImInfty.mul_discPow_mono (le_max_left m n) hm).add
      (IsBoundedAtImInfty.mul_discPow_mono (le_max_right m n) hn)
  | mul x y _ _ ihx ihy =>
    obtain ⟨hxm, ⟨m, hm⟩, hxT⟩ := ihx
    obtain ⟨hym, ⟨n, hn⟩, hyT⟩ := ihy
    refine ⟨hxm.mul hym, ⟨m + n, ?_⟩, fun τ => by simp only [Pi.mul_apply, hxT, hyT]⟩
    have : (x * y * ⇑CuspForm.discriminant ^ (m + n) : ℍ → ℂ) =
        (x * ⇑CuspForm.discriminant ^ m) * (y * ⇑CuspForm.discriminant ^ n) := by
      rw [pow_add]; ring
    rw [this]
    exact hm.mul hn

omit [NeZero N] in
private lemma comp_smul_mem_adjoin (hg : GenData jf fricke) (γ : SL(2, ℤ)) {x : ℍ → ℂ}
    (hx : x ∈ Algebra.adjoin ℂ (Set.range (gen jf fricke))) :
    x ∘ (γ • ·) ∈ Algebra.adjoin ℂ (Set.range (gen jf fricke)) := by
  rw [mem_adjoin_gen_iff] at hx ⊢
  obtain ⟨P, rfl⟩ := hx
  exact ⟨_, (aeval_gen_comp_smul hg.jinv hg.fslash γ P).symm⟩

private theorem exists_isBoundedAtImInfty_of_mul_eq (hg : GenData jf fricke) {h q p : ℍ → ℂ}
    (hq : q ∈ Algebra.adjoin ℂ (Set.range (gen jf fricke)))
    (hp : p ∈ Algebra.adjoin ℂ (Set.range (gen jf fricke))) (hq0 : q ≠ 0) (hhq : h * q = p) :
    ∃ m : ℕ, IsBoundedAtImInfty (h * ⇑CuspForm.discriminant ^ m) := by
  obtain ⟨hqm, ⟨mq, hmq⟩, hqT⟩ := adjoin_props hg hq
  obtain ⟨_, ⟨mp, hmp⟩, _⟩ := adjoin_props hg hp
  have hQhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (q * ⇑CuspForm.discriminant ^ mq) :=
    mdiff_mul_discPow hqm mq
  have hQper : Function.Periodic ((q * ⇑CuspForm.discriminant ^ mq : ℍ → ℂ) ∘ ofComplex) N :=
    (periodic_comp_ofComplex_of_T hqT).mul (periodic_discPow_comp_ofComplex mq N)
  have hQ0 : (q * ⇑CuspForm.discriminant ^ mq : ℍ → ℂ) ≠ 0 := by
    intro hz
    apply hq0
    funext τ
    have := congrFun hz τ
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff',
      ne_eq] at this
    rcases this with h1 | ⟨h1, _⟩
    · exact h1
    · exact absurd h1 (ModularForm.discriminant_ne_zero τ)
  obtain ⟨r, C, A, hC, hlb⟩ := exists_qParam_pow_le hQhol hQper hmq hQ0
  obtain ⟨Mp, Ap, hMp⟩ := isBoundedAtImInfty_iff.mp hmp
  obtain ⟨MΔ, AΔ, hMΔ⟩ := isBoundedAtImInfty_iff.mp
    (ModularFormClass.bdd_at_infty CuspForm.discriminant)
  obtain ⟨c, hc, hcO⟩ := (CuspFormClass.exp_decay_atImInfty (h := 1) CuspForm.discriminant
    one_pos one_mem_strictPeriods_SL).exists_pos
  have hcO' := hcO.bound
  rw [Filter.Eventually, atImInfty_mem] at hcO'
  obtain ⟨Ac, hAc⟩ := hcO'
  refine ⟨mp + r, isBoundedAtImInfty_iff.mpr ⟨Mp * c ^ r * MΔ ^ mq / C,
    max (max A Ap) (max AΔ Ac), fun τ hτ => ?_⟩⟩
  have hA' : A ≤ τ.im := (le_max_left _ _).trans ((le_max_left _ _).trans hτ)
  have hAp' : Ap ≤ τ.im := (le_max_right _ _).trans ((le_max_left _ _).trans hτ)
  have hAΔ' : AΔ ≤ τ.im := (le_max_left _ _).trans ((le_max_right _ _).trans hτ)
  have hAc' : Ac ≤ τ.im := (le_max_right _ _).trans ((le_max_right _ _).trans hτ)
  set a : ℝ := ‖Function.Periodic.qParam N τ‖ with ha
  set d : ℝ := ‖CuspForm.discriminant τ‖ with hd
  have ha0 : 0 < a := by rw [ha, norm_pos_iff]; exact Complex.exp_ne_zero _
  have hd0 : 0 ≤ d := norm_nonneg _
  have hB := hlb τ hA'
  have hBpos : 0 < ‖(q * ⇑CuspForm.discriminant ^ mq) τ‖ := lt_of_lt_of_le (by positivity) hB
  have hY : ‖(p * ⇑CuspForm.discriminant ^ mp) τ‖ ≤ Mp := hMp τ hAp'
  have hMp0 : 0 ≤ Mp := (norm_nonneg _).trans hY
  have hdM : d ≤ MΔ := hMΔ τ hAΔ'
  have hMΔ0 : 0 ≤ MΔ := hd0.trans hdM
  have hde : d ≤ c * a := by
    have h1 : d ≤ c * ‖Real.exp (-2 * π * τ.im / 1)‖ := hAc τ hAc'
    have h2 : Real.exp (-2 * π * τ.im / 1) ≤ a := by
      rw [ha, Function.Periodic.norm_qParam]
      apply Real.exp_le_exp.mpr
      rw [div_one, UpperHalfPlane.coe_im]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
      have hN0 : (0 : ℝ) < N := one_pos.trans_le hN1
      rw [div_eq_mul_inv, neg_mul, neg_mul, neg_mul, neg_le_neg_iff]
      have : 2 * π * τ.im * (N : ℝ)⁻¹ ≤ 2 * π * τ.im * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [inv_le_one_iff₀]
        exact Or.inr hN1
      simpa using this
    calc d ≤ c * ‖Real.exp (-2 * π * τ.im / 1)‖ := h1
      _ = c * Real.exp (-2 * π * τ.im / 1) := by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ c * a := mul_le_mul_of_nonneg_left h2 hc.le
  have hX : ‖(h * ⇑CuspForm.discriminant ^ (mp + r)) τ‖ * ‖(q * ⇑CuspForm.discriminant ^ mq) τ‖
      = ‖(p * ⇑CuspForm.discriminant ^ mp) τ‖ * d ^ r * d ^ mq := by
    rw [← hhq]
    simp only [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, hd, pow_add]
    ring
  have hnum0 : 0 ≤ ‖(p * ⇑CuspForm.discriminant ^ mp) τ‖ * d ^ r * d ^ mq := by positivity
  calc ‖(h * ⇑CuspForm.discriminant ^ (mp + r)) τ‖
      = ‖(p * ⇑CuspForm.discriminant ^ mp) τ‖ * d ^ r * d ^ mq /
          ‖(q * ⇑CuspForm.discriminant ^ mq) τ‖ := by
        rw [eq_div_iff hBpos.ne', hX]
    _ ≤ ‖(p * ⇑CuspForm.discriminant ^ mp) τ‖ * d ^ r * d ^ mq / (C * a ^ r) :=
        div_le_div_of_nonneg_left hnum0 (by positivity) hB
    _ ≤ Mp * (c * a) ^ r * MΔ ^ mq / (C * a ^ r) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul (mul_le_mul hY (pow_le_pow_left₀ hd0 hde r) (by positivity) hMp0)
          (pow_le_pow_left₀ hd0 hdM mq) (by positivity) (by positivity)
    _ = Mp * c ^ r * MΔ ^ mq / C := by
        rw [mul_pow]
        field_simp

private theorem isBoundedAtImInfty_smul_quotient_of_aeval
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
    (hR4c : ∀ (v : Fin 2 → ZMod N) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ),
      fricke v (γ • τ) = fricke (Matrix.vecMul v
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ :
          Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) τ)
    (hR4b12 : (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jf ∧
        ∃ m : ℕ, IsBoundedAtImInfty (jf * ModularForm.discriminant ^ m)) ∧
      (∀ v : Fin 2 → ZMod N, v ≠ 0 → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fricke v) ∧
        ∃ m : ℕ, IsBoundedAtImInfty (fricke v * ModularForm.discriminant ^ m)))
    {G : ℍ → ℂ} (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (P₀ Q₀ : MvPolynomial (Option {v : Fin 2 → ZMod N // v ≠ 0}) ↥K)
    (hQ0 : MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
      o.elim jf fun v => fricke v.1) (Q₀.map (algebraMap ↥K ℂ)) ≠ 0)
    (hGQ : G * MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
        o.elim jf fun v => fricke v.1) (Q₀.map (algebraMap ↥K ℂ)) =
      MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
        o.elim jf fun v => fricke v.1) (P₀.map (algebraMap ↥K ℂ))) :
    ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∃ m : ℕ,
      IsBoundedAtImInfty ((G ∘ (γ • ·)) * ModularForm.discriminant ^ m) := by
  have _hL := hL
  have _hW := hW
  have _hfricke := hfricke
  have _hK := hK
  have _hG := hG
  intro γ
  have hg : GenData jf fricke := ⟨hR4b12.1.1, by simpa only [CuspForm.coe_discriminant] using
    hR4b12.1.2, fun v hv => (hR4b12.2 v hv).1, fun v hv => by
      simpa only [CuspForm.coe_discriminant] using (hR4b12.2 v hv).2, jf_smul hjf, hR4c⟩
  have hgen : (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} => o.elim jf fun v => fricke v.1) =
      gen jf fricke := rfl
  rw [hgen] at hQ0 hGQ
  set q : ℍ → ℂ := MvPolynomial.aeval (gen jf fricke) (Q₀.map (algebraMap ↥K ℂ)) with hqdef
  set p : ℍ → ℂ := MvPolynomial.aeval (gen jf fricke) (P₀.map (algebraMap ↥K ℂ)) with hpdef
  have hqmem : q ∈ Algebra.adjoin ℂ (Set.range (gen jf fricke)) := mem_adjoin_gen_iff.mpr ⟨_, rfl⟩
  have hpmem : p ∈ Algebra.adjoin ℂ (Set.range (gen jf fricke)) := mem_adjoin_gen_iff.mpr ⟨_, rfl⟩
  have hq0' : q ∘ (γ • ·) ≠ 0 := by
    intro hz
    apply hQ0
    funext τ
    have := congrFun hz (γ⁻¹ • τ)
    simpa only [comp_apply, smul_inv_smul, Pi.zero_apply] using this
  have hhq : (G ∘ (γ • ·)) * (q ∘ (γ • ·)) = p ∘ (γ • ·) := by
    funext τ
    exact congrFun hGQ (γ • τ)
  simpa only [CuspForm.coe_discriminant] using exists_isBoundedAtImInfty_of_mul_eq hg
    (comp_smul_mem_adjoin hg γ hqmem) (comp_smul_mem_adjoin hg γ hpmem) hq0' hhq

end Quotient

end R8cGlue

end GlueBFold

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
  have hjmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jf := by
    have : jf = fun τ => ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ := funext hjf
    rw [this]
    exact (ModularForm.E₄.holo'.pow 3).div CuspForm.discriminant.holo'
      ModularForm.discriminant_ne_zero
  refine ⟨hjmd, 1, ?_, ?_, ?_⟩
  · rw [hshape]
    have hper3 : Function.Periodic ((⇑(ModularForm.E₄.pow 3) : ℍ → ℂ) ∘ ofComplex) 1 :=
      SlashInvariantFormClass.periodic_comp_ofComplex (ModularForm.E₄.pow 3)
        one_mem_strictPeriods_SL
    simpa using hper3.nat_mul N
  · rw [hshape]
    exact ModularFormClass.bdd_at_infty (ModularForm.E₄.pow 3)
  · intro n
    rw [hshape, ModularFormClass.qExpansion_coeff_width (ModularForm.E₄.pow 3)
      one_mem_strictPeriods_SL (NeZero.ne N),
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL ModularForm.E₄ 3]
    split
    · obtain ⟨q, hq⟩ := ratCoeff_pow (ratCoeff_E (k := 4) (by norm_num) (by decide)) 3 (n / N)
      rw [hq]
      exact SubfieldClass.ratCast_mem K q
    · exact zero_mem _

end KPoleAlgebra

section AevalKit

open ModularForm

variable {N : ℕ} {K : IntermediateField ℚ ℂ}

private lemma kPole_fricke {fricke : (Fin 2 → ZMod N) → ℍ → ℂ}
    {v : Fin 2 → ZMod N}
    (hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fricke v))
    (hper : Function.Periodic ((fricke v * ModularForm.discriminant ^ 1) ∘
      UpperHalfPlane.ofComplex) N)
    (hbd : IsBoundedAtImInfty (fricke v * ModularForm.discriminant ^ 1))
    (hmem : ∀ n : ℕ, (qExpansion N (fricke v * ModularForm.discriminant ^ 1)).coeff n ∈ K) :
    KPole K N (fricke v) := by
  have hsh : (fricke v * ⇑CuspForm.discriminant ^ 1 : ℍ → ℂ) =
      fricke v * ModularForm.discriminant ^ 1 := by
    funext τ
    simp only [Pi.mul_apply, pow_one]
    rw [congrFun CuspForm.coe_discriminant τ]
  exact ⟨hmd, 1, by rw [hsh]; exact hper, by rw [hsh]; exact hbd, by rw [hsh]; exact hmem⟩

private lemma kPole_aeval [NeZero N]
    {fricke : (Fin 2 → ZMod N) → ℍ → ℂ} {jf : ℍ → ℂ}
    (hkjf : KPole K N jf)
    (hkfr : ∀ v : {v : Fin 2 → ZMod N // v ≠ 0}, KPole K N (fricke v.1))
    (p : MvPolynomial (Option {v : Fin 2 → ZMod N // v ≠ 0}) ↥K) :
    KPole K N (MvPolynomial.aeval
      (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} => o.elim jf fun v => fricke v.1)
      (p.map (algebraMap ↥K ℂ))) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C, MvPolynomial.aeval_C]
    have htower : (algebraMap ℂ (ℍ → ℂ)) ((algebraMap ↥K ℂ) c) =
        algebraMap ↥K (ℍ → ℂ) c := by
      rw [← IsScalarTower.algebraMap_apply]
    rw [htower]
    exact kPole_algebraMap c
  | add p q hp hq =>
    rw [map_add, map_add]
    exact KPole.add hp hq
  | mul_X p o hp =>
    rw [map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.aeval_X]
    refine KPole.mul hp ?_
    cases o with
    | none => exact hkjf
    | some v => exact hkfr v

end AevalKit

section Descent

/-- Let `N ≠ 0`, and let `S` be a set of functions satisfying `KPole K N`. If `u` satisfies
`KPole K N` and lies in the `ℂ`-span of `S`, then `u` lies in the `K`-span of `S`. -/
private lemma mem_span_of_mem_span_complex {N : ℕ} [NeZero N] {K : IntermediateField ℚ ℂ}
    {S : Set (ℍ → ℂ)} (hS : ∀ f ∈ S, KPole K N f) {u : ℍ → ℂ} (hu : KPole K N u)
    (h : u ∈ Submodule.span ℂ S) : u ∈ Submodule.span ↥K S := by
  by_contra hn
  obtain ⟨b, hbS, hspan, hb⟩ := exists_linearIndependent ↥K S
  rw [← hspan] at hn
  have hC : LinearIndepOn ℂ id (insert u b) :=
    linearIndependent_complex_of_qExpansion_coeff_mem N K _
      (fun f => Set.forall_mem_insert.mpr ⟨hu, fun g hg => hS g (hbS hg)⟩ f.1 f.2)
      (LinearIndepOn.id_insert hb hn)
  refine ((linearIndepOn_id_insert fun hub => hn (Submodule.subset_span hub)).mp hC).2 ?_
  exact Submodule.span_le.mpr (fun f hf =>
    Submodule.span_subset_span ↥K ℂ b (hspan ▸ Submodule.subset_span hf)) h

/-- If `g * q = p`, then multiplying `g ^ d + ∑_{i < d} (∑_{k < D} c (i, k) * z ^ k) * g ^ i` by
`q ^ d` gives `p ^ d + ∑_{i < d, k < D} c (i, k) * (z ^ k * (q ^ (d - i) * p ^ i))`. -/
private lemma clear_denominators {g q p : ℂ} (h : g * q = p) (z : ℂ) {d D : ℕ}
    (c : Fin d × Fin D → ℂ) :
    (g ^ d + ∑ i : Fin d, (∑ k : Fin D, c (i, k) * z ^ (k : ℕ)) * g ^ (i : ℕ)) * q ^ d =
      p ^ d + ∑ ik : Fin d × Fin D,
        c ik * (z ^ (ik.2 : ℕ) * (q ^ (d - (ik.1 : ℕ)) * p ^ (ik.1 : ℕ))) := by
  subst h
  rw [add_mul, ← mul_pow, Finset.sum_mul, Fintype.sum_prod_type]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← pow_sub_mul_pow q i.2.le, mul_pow]
  ring

end Descent

end Aux

open _root_.FrickeFunctions.FrickeQuotientMonicRel.Aux Aux.R8cGlue in
/-- Let `K = ℚ(ζ_N)` and let `P₀`, `Q₀` be polynomials over `K` in `j` and the Fricke functions
`f_v`, `v ≠ 0`, with `Q₀ ≠ 0` after evaluation. If `G` is holomorphic and `G Q₀ = P₀` after
evaluation, then `G` satisfies a monic equation `G ^ d + ∑_{i < d} p_i (j) G ^ i = 0` with
`p_i` having coefficients in `K`. -/
public theorem _root_.ModularForm.exists_monicRel_j_K_of_mdifferentiable_frickeQuotient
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
    (G : ℍ → ℂ) (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (P₀ Q₀ : MvPolynomial (Option {v : Fin 2 → ZMod N // v ≠ 0}) ↥K)
    (hQ0 : MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
      o.elim jf fun v => fricke v.1) (Q₀.map (algebraMap ↥K ℂ)) ≠ 0)
    (hGQ : G * MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
        o.elim jf fun v => fricke v.1) (Q₀.map (algebraMap ↥K ℂ)) =
      MvPolynomial.aeval (fun o : Option {v : Fin 2 → ZMod N // v ≠ 0} =>
        o.elim jf fun v => fricke v.1) (P₀.map (algebraMap ↥K ℂ)))
    :
    ∃ (d : ℕ) (p : Fin d → Polynomial ℂ), (∀ (i : Fin d) (n : ℕ), (p i).coeff n ∈ K) ∧
      ∀ τ : ℍ, G τ ^ d + ∑ i : Fin d, (p i).eval (jf τ) * G τ ^ (i : ℕ) = 0 := by
  have hR4b12 : (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jf ∧
        ∃ m : ℕ, IsBoundedAtImInfty (jf * ModularForm.discriminant ^ m)) ∧
      (∀ v : Fin 2 → ZMod N, v ≠ 0 → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fricke v) ∧
        ∃ m : ℕ, IsBoundedAtImInfty (fricke v * ModularForm.discriminant ^ m)) :=
    ⟨(ModularForm.frickeFunction_orbit_package N L hL W hW fricke hfricke jf hjf).1,
      (ModularForm.frickeFunction_orbit_package N L hL W hW fricke hfricke jf hjf).2.1⟩
  have hR4c : ∀ (v : Fin 2 → ZMod N) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ),
      fricke v (γ • τ) = fricke (Matrix.vecMul v
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ :
          Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) τ := by
    intro v γ τ; exact ModularForm.frickeFunction_smul N L hL W hW fricke hfricke v γ τ
  have hQrat : ∀ v : Fin 2 → ZMod N, v ≠ 0 →
      Function.Periodic ((fricke v * ModularForm.discriminant ^ 1) ∘
        UpperHalfPlane.ofComplex) N ∧
      IsBoundedAtImInfty (fricke v * ModularForm.discriminant ^ 1) ∧
      ∀ n : ℕ, (UpperHalfPlane.qExpansion N
        (fricke v * ModularForm.discriminant ^ 1)).coeff n ∈ K := by
    intro v hv; rw [pow_one, hK]
    exact ⟨ModularForm.periodic_frickeFunction_mul_discriminant N L hL W hW fricke hfricke hv,
      ModularForm.isBoundedAtImInfty_frickeFunction_mul_discriminant N L hL W hW fricke hfricke hv,
      ModularForm.qExpansion_coeff_frickeFunction_mul_discriminant_mem N L hL W hW fricke hfricke
        hv⟩
  classical
  set gen : Option {v : Fin 2 → ZMod N // v ≠ 0} → ℍ → ℂ :=
    fun o => o.elim jf fun v => fricke v.1 with hgen
  set Pt : ℍ → ℂ := MvPolynomial.aeval gen (P₀.map (algebraMap ↥K ℂ)) with hPt
  set Qt : ℍ → ℂ := MvPolynomial.aeval gen (Q₀.map (algebraMap ↥K ℂ)) with hQt
  have hkjf : KPole K N jf := kPole_jf K hjf
  have hkfr : ∀ v : {v : Fin 2 → ZMod N // v ≠ 0}, KPole K N (fricke v.1) := fun v =>
    kPole_fricke ((hR4b12.2 v.1 v.2).1) (hQrat v.1 v.2).1 (hQrat v.1 v.2).2.1
      (hQrat v.1 v.2).2.2
  have hkA : ∀ r : MvPolynomial (Option {v : Fin 2 → ZMod N // v ≠ 0}) ↥K,
      KPole K N (MvPolynomial.aeval gen (r.map (algebraMap ↥K ℂ))) := fun r =>
    kPole_aeval hkjf hkfr r
  have hrange : Set.range gen =
      insert jf {g : ℍ → ℂ | ∃ v : Fin 2 → ZMod N, v ≠ 0 ∧ g = fricke v} := by
    ext g
    constructor
    · rintro ⟨o, rfl⟩
      cases o with
      | none => exact Set.mem_insert _ _
      | some v => exact Set.mem_insert_of_mem _ ⟨v.1, v.2, rfl⟩
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨v, hv⟩, rfl⟩
  have hmemA : ∀ r : MvPolynomial (Option {v : Fin 2 → ZMod N // v ≠ 0}) ℂ,
      MvPolynomial.aeval gen r ∈ Algebra.adjoin ℂ
        (insert jf {g : ℍ → ℂ | ∃ v : Fin 2 → ZMod N, v ≠ 0 ∧ g = fricke v}) := by
    intro r
    rw [← hrange, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨r, rfl⟩
  have hpb := R8cGlue.isBoundedAtImInfty_smul_quotient_of_aeval N L hL W hW fricke hfricke
    jf hjf K hK hR4c hR4b12 hG P₀ Q₀ hQ0 hGQ
  obtain ⟨d, p, hrel⟩ := ModularForm.exists_monicRel_j_of_mdifferentiable_levelFraction N L hL
    W hW fricke hfricke jf hjf (hmemA (P₀.map (algebraMap ↥K ℂ)))
    (hmemA (Q₀.map (algebraMap ↥K ℂ))) hQ0 hG hGQ hpb
  have hGQτ : ∀ τ : ℍ, G τ * Qt τ = Pt τ := fun τ => by
    have := congrFun hGQ τ
    simpa using this
  set D : ℕ := (Finset.univ.sup fun i : Fin d => (p i).natDegree) + 1 with hD
  have hdeg : ∀ i : Fin d, (p i).natDegree < D := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i : Fin d => (p i).natDegree)
      (Finset.mem_univ i))
  set u : Option (Fin d × Fin D) → ℍ → ℂ := fun o => o.elim
    (MvPolynomial.aeval gen ((P₀ ^ d).map (algebraMap ↥K ℂ)))
    (fun ik => MvPolynomial.aeval gen
      ((MvPolynomial.X none ^ (ik.2 : ℕ) *
        (Q₀ ^ (d - (ik.1 : ℕ)) * P₀ ^ (ik.1 : ℕ))).map (algebraMap ↥K ℂ))) with hu
  have hu_top : ∀ τ : ℍ, u none τ = Pt τ ^ d := by
    intro τ
    simp only [hu, Option.elim, map_pow, Pi.pow_apply, hPt]
  have hu_mon : ∀ (ik : Fin d × Fin D) (τ : ℍ), u (some ik) τ =
      jf τ ^ (ik.2 : ℕ) * (Qt τ ^ (d - (ik.1 : ℕ)) * Pt τ ^ (ik.1 : ℕ)) := by
    intro ik τ
    simp only [hu, Option.elim, map_mul, map_pow, MvPolynomial.map_X,
      MvPolynomial.aeval_X, Pi.mul_apply, Pi.pow_apply, hPt, hQt, hgen]
  have hkU : ∀ o, KPole K N (u o) := by
    intro o
    cases o with
    | none => exact hkA _
    | some ik => exact hkA _
  have hclear : ∀ (c : Fin d × Fin D → ℂ) (τ : ℍ),
      (G τ ^ d + ∑ i : Fin d, (∑ k : Fin D, c (i, k) * jf τ ^ (k : ℕ)) * G τ ^ (i : ℕ)) *
        Qt τ ^ d = (u none + ∑ ik, c ik • u (some ik)) τ := by
    intro c τ
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hu_top, hu_mon]
    exact clear_denominators (hGQτ τ) (jf τ) c
  have hfunrel : u none + ∑ ik : Fin d × Fin D, (p ik.1).coeff ik.2 • u (some ik) = 0 := by
    funext τ
    rw [← hclear, Pi.zero_apply, mul_eq_zero, ← hrel τ]
    refine Or.inl (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
    rw [Polynomial.eval_eq_sum_range' (hdeg i), Finset.sum_range]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ↥K).mp
    (mem_span_of_mem_span_complex (S := Set.range fun ik => u (some ik))
      (by rintro _ ⟨ik, rfl⟩; exact hkU _) (hkU none) (by
        rw [eq_neg_of_add_eq_zero_left hfunrel]
        exact neg_mem (sum_mem fun ik _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨ik, rfl⟩))))
  set p' : Fin d → Polynomial ℂ := fun i =>
    ∑ k : Fin D, Polynomial.C ((-c (i, k) : ↥K) : ℂ) * Polynomial.X ^ (k : ℕ) with hp'
  have hp'coeff : ∀ (i : Fin d) (n : ℕ), (p' i).coeff n ∈ K := by
    intro i n
    rw [hp', Polynomial.finsetSum_coeff]
    refine sum_mem fun k _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split
    · rw [mul_one]
      exact SetLike.coe_mem _
    · rw [mul_zero]
      exact zero_mem _
  have hp'eval : ∀ (i : Fin d) (z : ℂ),
      (p' i).eval z = ∑ k : Fin D, ((-c (i, k) : ↥K) : ℂ) * z ^ (k : ℕ) := by
    intro i z
    simp only [hp', Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hKfun : u none + ∑ ik : Fin d × Fin D, ((-c ik : ↥K) : ℂ) • u (some ik) = 0 := by
    have hsmul : ∀ ik, ((-c ik : ↥K) : ℂ) • u (some ik) = -(c ik • u (some ik)) := fun ik =>
      (algebraMap_smul ℂ (-c ik) (u (some ik))).trans (neg_smul _ _)
    simp only [hsmul, Finset.sum_neg_distrib, hc, add_neg_cancel]
  have hhmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (G ^ d + ∑ i : Fin d, (fun τ => (p' i).eval (jf τ)) * G ^ (i : ℕ)) :=
    (hG.pow d).add (MDifferentiable.sum fun i _ =>
      ((Polynomial.differentiable (p' i)).mdifferentiable.comp hR4b12.1.1).mul (hG.pow _))
  have hmul0 : (G ^ d + ∑ i : Fin d, (fun τ => (p' i).eval (jf τ)) * G ^ (i : ℕ)) * Qt ^ d =
      0 := by
    funext τ
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Finset.sum_apply, hp'eval]
    exact (hclear (fun ik => ((-c ik : ↥K) : ℂ)) τ).trans (congrFun hKfun τ)
  rcases (UpperHalfPlane.mul_eq_zero_iff hhmd ((hkA Q₀).1.pow d)).mp hmul0 with hzero | hzero
  · refine ⟨d, p', hp'coeff, fun τ => ?_⟩
    simpa only [Pi.add_apply, Pi.pow_apply, Finset.sum_apply, Pi.mul_apply, Pi.zero_apply] using
      congrFun hzero τ
  · exact absurd (eq_zero_of_pow_eq_zero hzero) hQ0

end

end FrickeQuotientMonicRel

end FrickeFunctions
