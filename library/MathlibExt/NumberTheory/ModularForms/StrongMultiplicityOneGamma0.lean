/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.NewSubspaceGamma0
import MathlibExt.NumberTheory.ModularForms.AvgShiftQCoeff
import MathlibExt.NumberTheory.ModularForms.CharacterTwist
import MathlibExt.NumberTheory.ModularForms.CuspFormDecayAtCusps
import MathlibExt.NumberTheory.ModularForms.FrickeNewSubspace
import MathlibExt.NumberTheory.ModularForms.MultiplicityOneGamma0
import MathlibExt.NumberTheory.ModularForms.QCoeffExt
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0
import MathlibExt.NumberTheory.ModularForms.TraceGamma0Cosets
import MathlibExt.NumberTheory.ModularForms.TraceGamma0New

/-!
# Strong multiplicity one for weight-two newforms on `Γ₀(N)`

Let `M` and `N` be positive integers, and let `f` and `g` be normalized newforms of weight `2`
on `Γ₀(M)` and `Γ₀(N)` respectively (`CuspForm.IsGamma0Newform`). If their `q`-coefficients
agree at all but finitely many primes, then `M = N` and `f = g` as functions on the upper
half-plane (`CuspForm.IsGamma0Newform.eq_of_finite_qCoeff_prime_ne`).

The levels may differ and finitely many primes are left out, whereas multiplicity one at a fixed
level `N` (`CuspForm.IsGamma0Newform.eq_smul_of_mem_newSubmoduleGamma0_of_heckeTLin_eq`) assumes
equal eigenvalues of `T_ℓ` for every prime `ℓ ∤ N`.

The result is due to A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185
(1970). This formalisation makes no claim of independence or priority.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory UpperHalfPlane Matrix CongruenceSubgroup ModularForm ModularFormClass
open scoped MatrixGroups Pointwise

namespace CuspForm

/-! ### The normalised Petersson mean -/

-- The mean over `H \ ℍ` does not change when `H` shrinks.
private lemma index_inv_mul_setIntegral_of_le {H H' : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    [H'.FiniteIndex] (hle : H ≤ H') (h1 : (-1 : SL(2, ℤ)) ∈ H) {Φ : ℍ → ℂ}
    (hinv : ∀ γ ∈ H', ∀ τ : ℍ, Φ (γ • τ) = Φ τ)
    (hint : IntegrableOn Φ (gammaFundamentalSet H')) :
    (H.index : ℂ)⁻¹ * ∫ τ in gammaFundamentalSet H, Φ τ =
      (H'.index : ℂ)⁻¹ * ∫ τ in gammaFundamentalSet H', Φ τ := by
  have h0 : ((H.relIndex H' : ℕ) : ℂ) ≠ 0 := by
    have h := Subgroup.relIndex_mul_index hle
    exact Nat.cast_ne_zero.2 (left_ne_zero_of_mul (h ▸ Subgroup.FiniteIndex.index_ne_zero))
  have h2 : ((H'.index : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  rw [setIntegral_gammaFundamentalSet_of_le hle (hle h1) h1 hinv hint,
    ← Subgroup.relIndex_mul_index hle, nsmul_eq_mul, Nat.cast_mul]
  field_simp

private lemma integrableOn_of_continuous_of_bdd {Φ : ℍ → ℂ} (hc : Continuous Φ)
    (hb : ∃ C, ∀ τ, ‖Φ τ‖ ≤ C) (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    IntegrableOn Φ (gammaFundamentalSet H) := by
  obtain ⟨C, hC⟩ := hb
  exact Measure.integrableOn_of_bounded
    (GammaFundamentalSet.volume_gammaFundamentalSet_lt_top H).ne hc.aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

-- The mean of a function on `ℍ` invariant under some `±Γ(D)`, `D ≠ 0`: its integral over a
-- fundamental set of `±Γ(D)` divided by the index of `±Γ(D)` in `SL(2, ℤ)`.
open Classical in
private noncomputable def mean (Φ : ℍ → ℂ) : ℂ :=
  if h : ∃ D : ℕ, D ≠ 0 ∧ ∀ γ ∈ (Gamma D).adjoinNegOne, ∀ τ : ℍ, Φ (γ • τ) = Φ τ then
    ((Gamma h.choose).adjoinNegOne.index : ℂ)⁻¹ *
      ∫ τ in gammaFundamentalSet (Gamma h.choose).adjoinNegOne, Φ τ
  else 0

private lemma adjoinNegOne_le {G H : Subgroup SL(2, ℤ)} (h : G ≤ H) (h1 : (-1 : SL(2, ℤ)) ∈ H) :
    G.adjoinNegOne ≤ H :=
  (Subgroup.adjoinNegOne_mono h).trans (Subgroup.adjoinNegOne_eq_self_iff.2 h1).le

-- The mean may be computed on any congruence subgroup containing `-1` under which the function is
-- invariant.
private lemma mean_eq {Φ : ℍ → ℂ} (hc : Continuous Φ) (hb : ∃ C, ∀ τ, ‖Φ τ‖ ≤ C)
    {H : Subgroup SL(2, ℤ)} (hH : IsCongruenceSubgroup H) (h1 : (-1 : SL(2, ℤ)) ∈ H)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, Φ (γ • τ) = Φ τ) :
    mean Φ = (H.index : ℂ)⁻¹ * ∫ τ in gammaFundamentalSet H, Φ τ := by
  have h : ∃ D : ℕ, D ≠ 0 ∧ ∀ γ ∈ (Gamma D).adjoinNegOne, ∀ τ : ℍ, Φ (γ • τ) = Φ τ := by
    obtain ⟨D, hD, hle⟩ := hH
    exact ⟨D, hD, fun γ hγ => hinv γ (adjoinNegOne_le hle h1 hγ)⟩
  have hfin := hH.finiteIndex
  rw [mean, dite_eq_left h]
  have hD : NeZero h.choose := ⟨h.choose_spec.1⟩
  rw [← index_inv_mul_setIntegral_of_le (H := (Gamma h.choose).adjoinNegOne ⊓ H) inf_le_left
      ⟨Subgroup.neg_one_mem_adjoinNegOne _, h1⟩ h.choose_spec.2
      (integrableOn_of_continuous_of_bdd hc hb _),
    index_inv_mul_setIntegral_of_le (H := (Gamma h.choose).adjoinNegOne ⊓ H) inf_le_right
      ⟨Subgroup.neg_one_mem_adjoinNegOne _, h1⟩ hinv
      (integrableOn_of_continuous_of_bdd hc hb _)]

/-! ### Automorphic functions of weight two and their pairing -/

-- Continuous functions with `‖φ‖ y` bounded, invariant in weight `2` under some `Γ(D)`.
private structure Adm (φ : ℍ → ℂ) : Prop where
  cont : Continuous φ
  bdd : ∃ C, ∀ τ : ℍ, ‖φ τ‖ * τ.im ≤ C
  inv : ∃ D : ℕ, D ≠ 0 ∧ ∀ γ ∈ Gamma D, φ ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = φ

-- The images in `GL(2, ℝ)` of the rational matrices of positive determinant.
private def IsRat (α : GL (Fin 2) ℝ) : Prop :=
  0 < (GeneralLinearGroup.det α : ℝ) ∧
    ∃ g : GL (Fin 2) ℚ, α = GeneralLinearGroup.map (Rat.castHom ℝ) g

-- The mean of `conj φ · ψ · y²`.
private noncomputable def pair (φ ψ : ℍ → ℂ) : ℂ := mean (UpperHalfPlane.petersson 2 φ ψ)

private lemma Gamma_le_Gamma_of_dvd {a b : ℕ} (h : a ∣ b) : Gamma b ≤ Gamma a := by
  obtain ⟨c, rfl⟩ := h
  intro γ hγ
  obtain ⟨X, hX⟩ := exists_eq_one_add_smul hγ
  exact mem_Gamma_of_eq (X := (c : ℤ) • X) (by rw [hX, smul_smul, Nat.cast_mul])

private lemma norm_petersson_two (φ ψ : ℍ → ℂ) (τ : ℍ) :
    ‖UpperHalfPlane.petersson 2 φ ψ τ‖ = (‖φ τ‖ * τ.im) * (‖ψ τ‖ * τ.im) := by
  rw [norm_petersson, zpow_ofNat]
  ring

private lemma Adm.continuous_petersson {φ ψ : ℍ → ℂ} (hφ : Adm φ) (hψ : Adm ψ) :
    Continuous (UpperHalfPlane.petersson 2 φ ψ) :=
  UpperHalfPlane.petersson_continuous 2 hφ.cont hψ.cont

private lemma Adm.bdd_petersson {φ ψ : ℍ → ℂ} (hφ : Adm φ) (hψ : Adm ψ) :
    ∃ C, ∀ τ, ‖UpperHalfPlane.petersson 2 φ ψ τ‖ ≤ C := by
  obtain ⟨C₁, h₁⟩ := hφ.bdd
  obtain ⟨C₂, h₂⟩ := hψ.bdd
  refine ⟨C₁ * C₂, fun τ => ?_⟩
  rw [norm_petersson_two]
  exact mul_le_mul (h₁ τ) (h₂ τ) (mul_nonneg (norm_nonneg _) τ.im_pos.le)
    ((mul_nonneg (norm_nonneg _) τ.im_pos.le).trans (h₁ τ))

private lemma det_mapGL_pos (γ : SL(2, ℤ)) :
    (0 : ℝ) < (GeneralLinearGroup.det (SpecialLinearGroup.mapGL ℝ γ) : ℝ) := by
  rw [SpecialLinearGroup.det_mapGL, Units.val_one]
  exact one_pos

-- `petersson 2 φ ψ` is invariant under `γ` when `φ` and `ψ` are.
private lemma petersson_smul_eq {φ ψ : ℍ → ℂ} {γ : SL(2, ℤ)}
    (hφ : φ ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = φ)
    (hψ : ψ ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = ψ) (τ : ℍ) :
    UpperHalfPlane.petersson 2 φ ψ (γ • τ) = UpperHalfPlane.petersson 2 φ ψ τ := by
  rw [MulAction.compHom_smul_def, ← petersson_slash_of_det_pos (det_mapGL_pos γ),
    hφ, hψ]

private lemma petersson_smul_eq_of_mem_adjoinNegOne {φ ψ : ℍ → ℂ} {G : Subgroup SL(2, ℤ)}
    (hφ : ∀ γ ∈ G, φ ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = φ)
    (hψ : ∀ γ ∈ G, ψ ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = ψ) :
    ∀ γ ∈ G.adjoinNegOne, ∀ τ : ℍ,
      UpperHalfPlane.petersson 2 φ ψ (γ • τ) = UpperHalfPlane.petersson 2 φ ψ τ := by
  rintro γ (hγ | hγ) τ
  · exact petersson_smul_eq (hφ γ hγ) (hψ γ hγ) τ
  · rw [← ModularGroup.SL_neg_smul]
    exact petersson_smul_eq (hφ _ hγ) (hψ _ hγ) τ

-- A common level for two functions.
private lemma Adm.exists_common {φ ψ : ℍ → ℂ} (hφ : Adm φ) (hψ : Adm ψ) : ∃ D : ℕ, D ≠ 0 ∧
    (∀ γ ∈ Gamma D, φ ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = φ) ∧
    ∀ γ ∈ Gamma D, ψ ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = ψ := by
  obtain ⟨D₁, h₁, H₁⟩ := hφ.inv
  obtain ⟨D₂, h₂, H₂⟩ := hψ.inv
  exact ⟨D₁ * D₂, mul_ne_zero h₁ h₂,
    fun γ hγ => H₁ γ (Gamma_le_Gamma_of_dvd (dvd_mul_right _ _) hγ),
    fun γ hγ => H₂ γ (Gamma_le_Gamma_of_dvd (dvd_mul_left _ _) hγ)⟩

private lemma isCongruenceSubgroup_adjoinNegOne_Gamma {D : ℕ} (hD : D ≠ 0) :
    IsCongruenceSubgroup (Gamma D).adjoinNegOne :=
  ⟨D, hD, Subgroup.le_adjoinNegOne _⟩

private lemma pair_eq {φ ψ : ℍ → ℂ} (hφ : Adm φ) (hψ : Adm ψ) {D : ℕ} (hD : D ≠ 0)
    (h₁ : ∀ γ ∈ Gamma D, φ ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = φ)
    (h₂ : ∀ γ ∈ Gamma D, ψ ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = ψ) :
    pair φ ψ = ((Gamma D).adjoinNegOne.index : ℂ)⁻¹ *
      ∫ τ in gammaFundamentalSet (Gamma D).adjoinNegOne, UpperHalfPlane.petersson 2 φ ψ τ :=
  mean_eq (hφ.continuous_petersson hψ) (hφ.bdd_petersson hψ)
    (isCongruenceSubgroup_adjoinNegOne_Gamma hD) (Subgroup.neg_one_mem_adjoinNegOne _)
    (petersson_smul_eq_of_mem_adjoinNegOne h₁ h₂)

/-! ### Closure properties -/

private lemma Adm.add {φ ψ : ℍ → ℂ} (hφ : Adm φ) (hψ : Adm ψ) : Adm (φ + ψ) where
  cont := hφ.cont.add hψ.cont
  bdd := by
    obtain ⟨C₁, h₁⟩ := hφ.bdd
    obtain ⟨C₂, h₂⟩ := hψ.bdd
    refine ⟨C₁ + C₂, fun τ => ?_⟩
    calc ‖(φ + ψ) τ‖ * τ.im ≤ (‖φ τ‖ + ‖ψ τ‖) * τ.im :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) τ.im_pos.le
      _ ≤ C₁ + C₂ := by rw [add_mul]; exact add_le_add (h₁ τ) (h₂ τ)
  inv := by
    obtain ⟨D, hD, h₁, h₂⟩ := hφ.exists_common hψ
    exact ⟨D, hD, fun γ hγ => by rw [SlashAction.add_slash, h₁ γ hγ, h₂ γ hγ]⟩

private lemma σ_of_det_pos {α : GL (Fin 2) ℝ} (h : 0 < (GeneralLinearGroup.det α : ℝ)) :
    σ α = .refl ℝ ℂ := by
  rw [UpperHalfPlane.σ, ite_eq_left h]

private lemma smul_slash_of_det_pos {α : GL (Fin 2) ℝ}
    (h : 0 < (GeneralLinearGroup.det α : ℝ)) (c : ℂ) (φ : ℍ → ℂ) :
    (c • φ) ∣[(2 : ℤ)] α = c • (φ ∣[(2 : ℤ)] α) := by
  rw [ModularForm.smul_slash, σ_of_det_pos h]
  rfl

private lemma Adm.const_smul {φ : ℍ → ℂ} (hφ : Adm φ) (c : ℂ) : Adm (c • φ) where
  cont := hφ.cont.const_smul c
  bdd := by
    obtain ⟨C, h⟩ := hφ.bdd
    refine ⟨‖c‖ * C, fun τ => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h τ) (norm_nonneg _)
  inv := by
    obtain ⟨D, hD, h⟩ := hφ.inv
    exact ⟨D, hD, fun γ hγ => by rw [smul_slash_of_det_pos (det_mapGL_pos γ), h γ hγ]⟩

private lemma Adm.zero : Adm (0 : ℍ → ℂ) where
  cont := continuous_const
  bdd := ⟨0, fun τ => by simp⟩
  inv := ⟨1, one_ne_zero, fun γ _ => SlashAction.zero_slash _ _⟩

private lemma Adm.neg {φ : ℍ → ℂ} (hφ : Adm φ) : Adm (-φ) := by
  simpa using hφ.const_smul (-1)

private lemma Adm.sub {φ ψ : ℍ → ℂ} (hφ : Adm φ) (hψ : Adm ψ) : Adm (φ - ψ) := by
  simpa [sub_eq_add_neg] using hφ.add hψ.neg

private lemma Adm.sum {ι : Type*} {s : Finset ι} {φ : ι → ℍ → ℂ} (h : ∀ i ∈ s, Adm (φ i)) :
    Adm (∑ i ∈ s, φ i) :=
  Finset.sum_induction φ Adm (fun _ _ => Adm.add) Adm.zero h

private lemma isRat_mapGL (γ : SL(2, ℤ)) : IsRat (SpecialLinearGroup.mapGL ℝ γ) :=
  ⟨det_mapGL_pos γ, SpecialLinearGroup.mapGL ℚ γ,
    (SpecialLinearGroup.map_mapGL (S := ℚ) (T := ℝ) γ).symm⟩

private lemma IsRat.mul {α β : GL (Fin 2) ℝ} (hα : IsRat α) (hβ : IsRat β) : IsRat (α * β) := by
  obtain ⟨hα, g, rfl⟩ := hα
  obtain ⟨hβ, g', rfl⟩ := hβ
  exact ⟨by rw [map_mul, Units.val_mul]; exact mul_pos hα hβ, g * g', (map_mul _ _ _).symm⟩

private lemma isRat_twistTranslate (x : ℚ) : IsRat (twistTranslate x) := by
  refine ⟨?_, _, rfl⟩
  rw [GeneralLinearGroup.val_det_apply, twistTranslate_val]
  simp

private lemma continuous_slash {φ : ℍ → ℂ} (hφ : Continuous φ) {α : GL (Fin 2) ℝ}
    (hα : 0 < (GeneralLinearGroup.det α : ℝ)) : Continuous (φ ∣[(2 : ℤ)] α) := by
  have h : φ ∣[(2 : ℤ)] α = fun τ => φ (α • τ) *
      ((|(GeneralLinearGroup.det α : ℝ)| : ℝ) : ℂ) ^ ((2 : ℤ) - 1) *
        denom α τ ^ (-(2 : ℤ)) := by
    funext τ
    rw [ModularForm.slash_def, σ_of_det_pos hα]
    rfl
  rw [h]
  refine ((hφ.comp (continuous_const_smul α)).mul continuous_const).mul ?_
  refine Continuous.zpow₀ ?_ _ fun τ => Or.inl (denom_ne_zero α τ)
  unfold denom
  fun_prop

private lemma Adm.slash {φ : ℍ → ℂ} (hφ : Adm φ) {α : GL (Fin 2) ℝ} (hα : IsRat α) :
    Adm (φ ∣[(2 : ℤ)] α) where
  cont := continuous_slash hφ.cont hα.1
  bdd := by
    obtain ⟨C, hC⟩ := hφ.bdd
    refine ⟨C, fun τ => ?_⟩
    have h := congrArg norm (petersson_slash_of_det_pos hα.1 φ φ τ)
    rw [norm_petersson_two, norm_petersson_two] at h
    have h1 : 0 ≤ ‖(φ ∣[(2 : ℤ)] α) τ‖ * τ.im := mul_nonneg (norm_nonneg _) τ.im_pos.le
    have h2 : 0 ≤ ‖φ (α • τ)‖ * (α • τ).im := mul_nonneg (norm_nonneg _) (α • τ).im_pos.le
    exact ((mul_self_inj h1 h2).1 h).trans_le (hC _)
  inv := by
    obtain ⟨D, hD, h⟩ := hφ.inv
    obtain ⟨-, g, rfl⟩ := hα
    have : NeZero D := ⟨hD⟩
    obtain ⟨N, hN, hle⟩ := (Gamma_is_cong_sub D).conjGL g
    refine ⟨N, hN, fun γ hγ => ?_⟩
    obtain ⟨δ, hδ, e⟩ := mem_conjGL.1 (hle hγ)
    have e' : GeneralLinearGroup.map (Rat.castHom ℝ) g * SpecialLinearGroup.mapGL ℝ γ =
        SpecialLinearGroup.mapGL ℝ δ * GeneralLinearGroup.map (Rat.castHom ℝ) g := by
      have e1 : SpecialLinearGroup.mapGL ℝ δ = GeneralLinearGroup.map (Rat.castHom ℝ) g *
          SpecialLinearGroup.mapGL ℝ γ * (GeneralLinearGroup.map (Rat.castHom ℝ) g)⁻¹ := e
      rw [e1, inv_mul_cancel_right]
    rw [← SlashAction.slash_mul, e', SlashAction.slash_mul, h δ hδ]

/-! ### Linearity, invariance and positivity of the pairing -/

private lemma pair_add_left {φ₁ φ₂ ψ : ℍ → ℂ} (h₁ : Adm φ₁) (h₂ : Adm φ₂) (hψ : Adm ψ) :
    pair (φ₁ + φ₂) ψ = pair φ₁ ψ + pair φ₂ ψ := by
  obtain ⟨D₁, hD₁, H₁, H₂⟩ := h₁.exists_common h₂
  obtain ⟨D₂, hD₂, H₃⟩ := hψ.inv
  have hD : D₁ * D₂ ≠ 0 := mul_ne_zero hD₁ hD₂
  have : NeZero (D₁ * D₂) := ⟨hD⟩
  have K₁ := fun γ hγ => H₁ γ (Gamma_le_Gamma_of_dvd (dvd_mul_right D₁ D₂) hγ)
  have K₂ := fun γ hγ => H₂ γ (Gamma_le_Gamma_of_dvd (dvd_mul_right D₁ D₂) hγ)
  have K₃ := fun γ hγ => H₃ γ (Gamma_le_Gamma_of_dvd (dvd_mul_left D₂ D₁) hγ)
  rw [pair_eq h₁ hψ hD K₁ K₃, pair_eq h₂ hψ hD K₂ K₃, pair_eq (h₁.add h₂) hψ hD
    (fun γ hγ => by rw [SlashAction.add_slash, K₁ γ hγ, K₂ γ hγ]) K₃, ← mul_add,
    ← integral_add (integrableOn_of_continuous_of_bdd (h₁.continuous_petersson hψ)
        (h₁.bdd_petersson hψ) _)
      (integrableOn_of_continuous_of_bdd (h₂.continuous_petersson hψ) (h₂.bdd_petersson hψ) _)]
  congr 2
  funext τ
  simp only [UpperHalfPlane.petersson, Pi.add_apply, map_add]
  ring

private lemma pair_conj_symm {φ ψ : ℍ → ℂ} (hφ : Adm φ) (hψ : Adm ψ) :
    pair φ ψ = starRingEnd ℂ (pair ψ φ) := by
  obtain ⟨D, hD, H₁, H₂⟩ := hφ.exists_common hψ
  rw [pair_eq hφ hψ hD H₁ H₂, pair_eq hψ hφ hD H₂ H₁, map_mul, map_inv₀, Complex.conj_natCast,
    ← integral_conj]
  congr 2
  funext τ
  exact petersson_symm 2 ψ φ τ

private lemma pair_add_right {φ ψ₁ ψ₂ : ℍ → ℂ} (hφ : Adm φ) (h₁ : Adm ψ₁) (h₂ : Adm ψ₂) :
    pair φ (ψ₁ + ψ₂) = pair φ ψ₁ + pair φ ψ₂ := by
  rw [pair_conj_symm hφ (h₁.add h₂), pair_add_left h₁ h₂ hφ, map_add, ← pair_conj_symm hφ h₁,
    ← pair_conj_symm hφ h₂]

private lemma pair_smul_left {φ ψ : ℍ → ℂ} (hφ : Adm φ) (hψ : Adm ψ) (c : ℂ) :
    pair (c • φ) ψ = starRingEnd ℂ c * pair φ ψ := by
  obtain ⟨D, hD, H₁, H₂⟩ := hφ.exists_common hψ
  rw [pair_eq hφ hψ hD H₁ H₂, pair_eq (hφ.const_smul c) hψ hD
    (fun γ hγ => by rw [smul_slash_of_det_pos (det_mapGL_pos γ), H₁ γ hγ]) H₂, mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  congr 1
  funext τ
  simp only [UpperHalfPlane.petersson, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

private lemma pair_smul_right {φ ψ : ℍ → ℂ} (hφ : Adm φ) (hψ : Adm ψ) (c : ℂ) :
    pair φ (c • ψ) = c * pair φ ψ := by
  rw [pair_conj_symm hφ (hψ.const_smul c), pair_smul_left hψ hφ, map_mul, Complex.conj_conj,
    ← pair_conj_symm hφ hψ]

private lemma pair_sum_left {ι : Type*} (s : Finset ι) {φ : ι → ℍ → ℂ} {ψ : ℍ → ℂ}
    (h : ∀ i ∈ s, Adm (φ i)) (hψ : Adm ψ) :
    pair (∑ i ∈ s, φ i) ψ = ∑ i ∈ s, pair (φ i) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pair_smul_left Adm.zero hψ 0
  | insert a s ha ih =>
    have hs := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      pair_add_left (h a (Finset.mem_insert_self a s)) (Adm.sum hs) hψ, ih hs]

private lemma pair_sum_right {ι : Type*} (s : Finset ι) {φ : ℍ → ℂ} {ψ : ι → ℍ → ℂ}
    (hφ : Adm φ) (h : ∀ i ∈ s, Adm (ψ i)) :
    pair φ (∑ i ∈ s, ψ i) = ∑ i ∈ s, pair φ (ψ i) := by
  rw [pair_conj_symm hφ (Adm.sum h), pair_sum_left s h hφ, map_sum]
  exact Finset.sum_congr rfl fun i hi => (pair_conj_symm hφ (h i hi)).symm

-- The pairing is invariant under the rational matrices of positive determinant.
private lemma pair_slash_slash {φ ψ : ℍ → ℂ} (hφ : Adm φ) (hψ : Adm ψ) {α : GL (Fin 2) ℝ}
    (hα : IsRat α) : pair (φ ∣[(2 : ℤ)] α) (ψ ∣[(2 : ℤ)] α) = pair φ ψ := by
  obtain ⟨D, hD, H₁, H₂⟩ := hφ.exists_common hψ
  have hpos := hα.1
  have hα' := hα
  obtain ⟨-, g, rfl⟩ := hα
  set α := GeneralLinearGroup.map (Rat.castHom ℝ) g
  set Γ := (Gamma D).adjoinNegOne
  have hΓ : IsCongruenceSubgroup Γ := isCongruenceSubgroup_adjoinNegOne_Gamma hD
  have hΓ1 : (-1 : SL(2, ℤ)) ∈ Γ := Subgroup.neg_one_mem_adjoinNegOne _
  -- `Γ₂ = α⁻¹ Γ α ∩ SL(2, ℤ)` and `Γ₁ = α Γ₂ α⁻¹`.
  set Γ₂ := conjGL Γ α
  set Γ₁ := conjGL Γ₂ α⁻¹
  have hΓ₂ : IsCongruenceSubgroup Γ₂ := hΓ.conjGL g
  have hΓ₁ : IsCongruenceSubgroup Γ₁ := by
    have h := hΓ₂.conjGL g⁻¹
    rwa [map_inv] at h
  have h₂1 : (-1 : SL(2, ℤ)) ∈ Γ₂ := neg_one_mem_conjGL hΓ1 _
  have h₁1 : (-1 : SL(2, ℤ)) ∈ Γ₁ := neg_one_mem_conjGL h₂1 _
  have hf₂ := hΓ₂.finiteIndex
  have hf₁ := hΓ₁.finiteIndex
  have m₂ : ∀ {γ : SL(2, ℤ)}, γ ∈ Γ₂ ↔ ∃ δ ∈ Γ,
      SpecialLinearGroup.mapGL ℝ δ = α * SpecialLinearGroup.mapGL ℝ γ * α⁻¹ := mem_conjGL
  have m₁ : ∀ {δ : SL(2, ℤ)}, δ ∈ Γ₁ ↔ ∃ γ ∈ Γ₂,
      SpecialLinearGroup.mapGL ℝ γ = α⁻¹ * SpecialLinearGroup.mapGL ℝ δ * α⁻¹⁻¹ := mem_conjGL
  have hle : Γ₁ ≤ Γ := by
    intro δ hδ
    obtain ⟨γ, hγ, e⟩ := m₁.1 hδ
    obtain ⟨δ', hδ', e'⟩ := m₂.1 hγ
    rw [e, inv_inv] at e'
    have : δ' = δ := SpecialLinearGroup.mapGL_injective (R := ℤ) (S := ℝ) (by rw [e']; group)
    exact this ▸ hδ'
  have h12 : ∀ γ ∈ Γ₂, ∃ δ ∈ Γ₁, α * SpecialLinearGroup.mapGL ℝ γ =
      SpecialLinearGroup.mapGL ℝ δ * α := by
    intro γ hγ
    obtain ⟨δ, hδ, e⟩ := m₂.1 hγ
    exact ⟨δ, m₁.2 ⟨γ, hγ, by rw [e]; group⟩, by rw [e]; group⟩
  have h21 : ∀ δ ∈ Γ₁, ∃ γ ∈ Γ₂, α * SpecialLinearGroup.mapGL ℝ γ =
      SpecialLinearGroup.mapGL ℝ δ * α := by
    intro δ hδ
    obtain ⟨γ, hγ, e⟩ := m₁.1 hδ
    exact ⟨γ, hγ, by rw [e]; group⟩
  have hinv := petersson_smul_eq_of_mem_adjoinNegOne H₁ H₂
  have hinv₁ : ∀ δ ∈ Γ₁, ∀ τ : ℍ, UpperHalfPlane.petersson 2 φ ψ (δ • τ) =
      UpperHalfPlane.petersson 2 φ ψ τ := fun δ hδ => hinv δ (hle hδ)
  have hpt : UpperHalfPlane.petersson 2 (φ ∣[(2 : ℤ)] α) (ψ ∣[(2 : ℤ)] α) =
      fun τ => UpperHalfPlane.petersson 2 φ ψ (α • τ) :=
    funext fun τ => petersson_slash_of_det_pos hpos φ ψ τ
  have hinv₂ : ∀ γ ∈ Γ₂, ∀ τ : ℍ,
      UpperHalfPlane.petersson 2 (φ ∣[(2 : ℤ)] α) (ψ ∣[(2 : ℤ)] α) (γ • τ) =
        UpperHalfPlane.petersson 2 (φ ∣[(2 : ℤ)] α) (ψ ∣[(2 : ℤ)] α) τ := by
    intro γ hγ τ
    obtain ⟨δ, hδ, e⟩ := h12 γ hγ
    rw [hpt]
    change UpperHalfPlane.petersson 2 φ ψ (α • γ • τ) = UpperHalfPlane.petersson 2 φ ψ (α • τ)
    rw [MulAction.compHom_smul_def, ← mul_smul, e, mul_smul,
      ← MulAction.compHom_smul_def (Matrix.SpecialLinearGroup.mapGL ℝ), hinv₁ δ hδ]
  have hsl := hφ.slash hα'
  have hsl' := hψ.slash hα'
  rw [pair, pair, mean_eq (hφ.continuous_petersson hψ) (hφ.bdd_petersson hψ) hΓ₁ h₁1 hinv₁,
    mean_eq (hsl.continuous_petersson hsl') (hsl.bdd_petersson hsl') hΓ₂ h₂1 hinv₂,
    index_eq_of_conj h₁1 h₂1 α h12 h21,
    setIntegral_gammaFundamentalSet_comp_smul h₁1 h₂1 α h12 h21 hinv₁, hpt]

private lemma slash_mapGL_eq {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) : ⇑f ∣[k] SpecialLinearGroup.mapGL ℝ γ = ⇑f :=
  SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)

private lemma adm_cuspForm {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2) : Adm ⇑f where
  cont := f.holo'.continuous
  bdd := by
    obtain ⟨C, hC⟩ := CuspFormClass.exists_bound f
    refine ⟨C, fun τ => (le_div_iff₀ τ.im_pos).1 ?_⟩
    simpa using hC τ
  inv := ⟨N, NeZero.ne N, fun γ hγ => slash_mapGL_eq f
    (adjoinNegOne_Gamma_le_Gamma0 dvd_rfl (Subgroup.le_adjoinNegOne _ hγ))⟩

private lemma eq_zero_of_pair_self {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2}
    (h : pair ⇑f ⇑f = 0) : f = 0 := by
  by_contra hf
  have h1 := mean_eq ((adm_cuspForm f).continuous_petersson (adm_cuspForm f))
    ((adm_cuspForm f).bdd_petersson (adm_cuspForm f)) (Gamma0_is_congruence N)
    (Gamma0_mem.2 (by simp))
    (fun γ hγ => petersson_smul_eq (slash_mapGL_eq f hγ) (slash_mapGL_eq f hγ))
  rw [← pair, h, ← petersson_eq_integral] at h1
  have h2 := (mul_eq_zero.1 h1.symm).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero))
  have h3 := (petersson_self_pos hf).2
  rw [h2] at h3
  exact lt_irrefl _ h3

/-! ### Averages that vanish -/

-- If `∑ i, φ ∣ α i = 0` and every `α i` fixes `ψ`, then `φ` is orthogonal to `ψ`.
private lemma pair_eq_zero_of_sum_slash {ι : Type*} [Fintype ι] [Nonempty ι] {φ ψ : ℍ → ℂ}
    (hφ : Adm φ) (hψ : Adm ψ) (α : ι → GL (Fin 2) ℝ) (hα : ∀ i, IsRat (α i))
    (h0 : ∑ i, φ ∣[(2 : ℤ)] α i = 0) (hfix : ∀ i, ψ ∣[(2 : ℤ)] α i = ψ) : pair φ ψ = 0 := by
  have h1 : ∑ i, pair (φ ∣[(2 : ℤ)] α i) ψ = 0 := by
    rw [← pair_sum_left _ (fun i _ => hφ.slash (hα i)) hψ, h0]
    simpa using pair_smul_left hφ hψ 0
  have h2 : ∀ i, pair (φ ∣[(2 : ℤ)] α i) ψ = pair φ ψ := fun i => by
    rw [← pair_slash_slash hφ hψ (hα i), hfix i]
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-! ### Orthogonality of a new form to the forms of lower level at `p` -/

-- `f ∣ γ` depends only on the coset `Γ₀(M) γ`.
private lemma slash_eq_of_mul_inv_mem {M : ℕ} (f : CuspForm (Gamma0 M) 2) {γ δ : SL(2, ℤ)}
    (h : γ * δ⁻¹ ∈ Gamma0 M) : ⇑f ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ =
      ⇑f ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ δ := by
  conv_rhs => rw [← slash_mapGL_eq f h, ← SlashAction.slash_mul, ← map_mul, inv_mul_cancel_right]

-- `!![1, 0; c, 1]`.
private def lowerSL (c : ℤ) : SL(2, ℤ) := ⟨!![1, 0; c, 1], by simp [det_fin_two_of]⟩

private lemma coe_lowerSL (c : ℤ) :
    ((lowerSL c : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; c, 1] := rfl

private lemma mat_congr {a b c d a' b' c' d' : ℝ} (h₁ : a = a') (h₂ : b = b') (h₃ : c = c')
    (h₄ : d = d') : !![a, b; c, d] = !![a', b'; c', d'] := by
  rw [h₁, h₂, h₃, h₄]

private lemma val_mapGL (γ : SL(2, ℤ)) :
    ((SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ), ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ);
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ), ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ)] :=
  Matrix.eta_fin_two _

private lemma val_mapGL_lowerSL (c : ℤ) :
    ((SpecialLinearGroup.mapGL ℝ (lowerSL c) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, 0; (c : ℝ), 1] := by
  rw [val_mapGL, coe_lowerSL]
  simp

private lemma lowerSL_mem {N : ℕ} {c : ℤ} (h : (N : ℤ) ∣ c) : lowerSL c ∈ Gamma0 N := by
  rw [Gamma0_mem, coe_lowerSL, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using h

private lemma lowerSL_mul_inv (c d : ℤ) : lowerSL c * (lowerSL d)⁻¹ = lowerSL (c - d) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_lowerSL,
    coe_lowerSL, coe_lowerSL]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two_of]
  ring

private lemma mem_Gamma0_of_mul_inv {M : ℕ} {γ δ : SL(2, ℤ)} {x : ℤ}
    (h : (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = M * x) :
    δ * γ⁻¹ ∈ Gamma0 M := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]
  refine ⟨x, h ▸ ?_⟩
  rw [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two]
  simp
  ring

-- For a new form `f` of level `M = p R` with `p ∣ R` and `c ≡ R (mod p R)`, the sum of
-- `f ∣ !![1, 0; -c j, 1]` over `0 ≤ j < p` vanishes.
private lemma sum_slash_lowerSL_eq_zero_of_dvd {M R p : ℕ} [NeZero M] (hp : p.Prime)
    (hM : M = p * R) (hpR : p ∣ R) {f : CuspForm (Gamma0 M) 2}
    (hf : f ∈ newSubmoduleGamma0 M 2) {c : ℤ} (hc : ((p : ℤ) * R) ∣ c - R) :
    ∑ j : Fin p, ⇑f ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ (lowerSL (-(c * (j : ℕ)))) = 0 := by
  have hR : NeZero R := ⟨fun h => NeZero.ne M (by rw [hM, h, mul_zero])⟩
  have h := congrArg DFunLike.coe (trace_eq_zero_of_dvd_of_ne_of_mem_newSubmoduleGamma0
    (M := R) (N := M) ⟨p, by rw [hM, mul_comm]⟩ (fun h => by
      have := Nat.pos_of_ne_zero hR.1
      have := hp.one_lt
      nlinarith) hf)
  rw [coe_trace_Gamma0_of_dvd_div hp hM hpR] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
  refine slash_eq_of_mul_inv_mem f ?_
  change lowerSL (-(c * (j : ℕ))) * (lowerSL (-((R : ℤ) * (j : ℕ))))⁻¹ ∈ Gamma0 M
  rw [lowerSL_mul_inv]
  refine lowerSL_mem ?_
  rw [hM, Nat.cast_mul]
  exact (hc.mul_right (-(j : ℕ) : ℤ)).trans (dvd_of_eq (by ring))

-- If `p ∤ R`, the sum vanishes after adding `f ∣ δ`, for any `δ ∈ Γ₀(R)` with `p ∣ δ₁₁`.
private lemma sum_slash_lowerSL_add_eq_zero_of_not_dvd {M R p : ℕ} [NeZero M] (hp : p.Prime)
    (hM : M = p * R) (hpR : ¬ p ∣ R) {f : CuspForm (Gamma0 M) 2}
    (hf : f ∈ newSubmoduleGamma0 M 2) {c : ℤ} (hc : ((p : ℤ) * R) ∣ c - R)
    {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma0 R)
    (hδ' : (p : ℤ) ∣ (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) :
    ∑ j : Fin p, ⇑f ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ (lowerSL (-(c * (j : ℕ)))) +
      ⇑f ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ δ = 0 := by
  have hR : NeZero R := ⟨fun h => NeZero.ne M (by rw [hM, h, mul_zero])⟩
  obtain ⟨a, b, hab⟩ : IsCoprime (p : ℤ) (R : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpR)
  let W : AtkinLehnerDatum M p := ⟨R, hM, a, -b, by linear_combination hab⟩
  have hWR : NeZero W.R := hR
  have h := congrArg DFunLike.coe (trace_eq_zero_of_dvd_of_ne_of_mem_newSubmoduleGamma0
    (M := W.R) (N := M) ⟨p, hM.trans (mul_comm p R)⟩ (fun h => by
      have := Nat.pos_of_ne_zero hR.1
      have := hp.one_lt
      change R = M at h
      nlinarith) hf)
  rw [coe_trace_Gamma0_of_atkinLehnerDatum hp W] at h
  refine Eq.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_) h
  · refine slash_eq_of_mul_inv_mem f ?_
    change lowerSL (-(c * (j : ℕ))) * (lowerSL (-((R : ℤ) * (j : ℕ))))⁻¹ ∈ Gamma0 M
    rw [lowerSL_mul_inv]
    refine lowerSL_mem ?_
    rw [hM, Nat.cast_mul]
    exact (hc.mul_right (-(j : ℕ) : ℤ)).trans (dvd_of_eq (by ring))
  · refine slash_eq_of_mul_inv_mem f ?_
    obtain ⟨x, hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hδ)
    obtain ⟨y, hy⟩ := hδ'
    have hMZ : (M : ℤ) = p * R := by exact_mod_cast hM
    refine mem_Gamma0_of_mul_inv (δ := δ) (x := x - y) ?_
    simp only [Matrix.of_apply, Matrix.cons_val', hx, hy, hMZ]
    simp
    ring

-- A new form of level `p R` is orthogonal to the functions invariant under `Γ₀(R e)`, `p ∤ e`.
private lemma pair_eq_zero_of_mem_new_of_Gamma0 {M R p e : ℕ} [NeZero M] (hp : p.Prime)
    (hM : M = p * R) (he : ¬ p ∣ e) {f : CuspForm (Gamma0 M) 2}
    (hf : f ∈ newSubmoduleGamma0 M 2) {ψ : ℍ → ℂ} (hψ : Adm ψ)
    (hinv : ∀ γ ∈ Gamma0 (R * e), ψ ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = ψ) :
    pair ⇑f ψ = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u, w, huw⟩ : IsCoprime (e : ℤ) (p : ℤ) :=
    (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 he)).symm
  have hc : ((p : ℤ) * R) ∣ (R : ℤ) * e * u - R := ⟨-w, by linear_combination (R : ℤ) * huw⟩
  have hL : ∀ j : ℕ, lowerSL (-((R : ℤ) * e * u * j)) ∈ Gamma0 (R * e) := fun j =>
    lowerSL_mem ⟨-(u * j), by push_cast; ring⟩
  by_cases hpR : p ∣ R
  · exact pair_eq_zero_of_sum_slash (adm_cuspForm f) hψ
      (fun j : Fin p => SpecialLinearGroup.mapGL ℝ (lowerSL (-((R : ℤ) * e * u * (j : ℕ)))))
      (fun _ => isRat_mapGL _) (sum_slash_lowerSL_eq_zero_of_dvd hp hM hpR hf hc)
      fun j => hinv _ (hL j)
  · obtain ⟨x, y, hxy⟩ : IsCoprime (p : ℤ) ((R * e : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h =>
        ((Nat.Prime.dvd_mul hp).1 h).elim hpR he)
    let δ : SL(2, ℤ) := ⟨!![x, -y; ((R * e : ℕ) : ℤ), (p : ℤ)], by
      rw [det_fin_two_of]; linear_combination hxy⟩
    have hδ : δ ∈ Gamma0 (R * e) := by
      rw [Gamma0_mem]
      change (((R * e : ℕ) : ℤ) : ZMod (R * e)) = 0
      rw [Int.cast_natCast, ZMod.natCast_self]
    refine pair_eq_zero_of_sum_slash (ι := Option (Fin p)) (adm_cuspForm f) hψ
      (fun o => o.elim (SpecialLinearGroup.mapGL ℝ δ) fun j =>
        SpecialLinearGroup.mapGL ℝ (lowerSL (-((R : ℤ) * e * u * (j : ℕ)))))
      (by rintro (_ | j) <;> exact isRat_mapGL _) ?_
      (by rintro (_ | j); exacts [hinv _ hδ, hinv _ (hL j)])
    rw [Fintype.sum_option, add_comm]
    exact sum_slash_lowerSL_add_eq_zero_of_not_dvd hp hM hpR hf hc
      (Gamma0_le_Gamma0_of_dvd (dvd_mul_right R e) hδ) dvd_rfl

private lemma slash_twistTranslate_eq_iff {φ : ℍ → ℂ} {x : ℚ} :
    φ ∣[(2 : ℤ)] twistTranslate x = φ ↔ ∀ τ : ℍ, φ ((x : ℝ) +ᵥ τ) = φ τ := by
  rw [funext_iff]
  exact forall_congr' fun τ => by rw [slash_twistTranslate]

private lemma slash_twistTranslate_slash (φ : ℍ → ℂ) (x y : ℚ) :
    (φ ∣[(2 : ℤ)] twistTranslate x) ∣[(2 : ℤ)] twistTranslate y =
      φ ∣[(2 : ℤ)] twistTranslate (x + y) := by
  funext τ
  rw [slash_twistTranslate, slash_twistTranslate, slash_twistTranslate, vadd_vadd, Rat.cast_add]

private lemma slash_twistTranslate_natCast_mul {φ : ℍ → ℂ} {x : ℚ}
    (h : φ ∣[(2 : ℤ)] twistTranslate x = φ) (j : ℕ) :
    φ ∣[(2 : ℤ)] twistTranslate (j * x) = φ := by
  rw [slash_twistTranslate_eq_iff] at h ⊢
  induction j with
  | zero => intro τ; simp
  | succ j ih =>
    intro τ
    rw [show (((j + 1 : ℕ) * x : ℚ) : ℝ) = (x : ℝ) + ((j * x : ℚ) : ℝ) by push_cast; ring,
      add_vadd, h, ih]

-- `W_M !![1, 0; -R j, 1] = T_{j/p} W_M` for `M = p R`.
private lemma frickeGL_mul_lowerSL {M R p : ℕ} [NeZero M] (hM : M = p * R) (j : ℕ) :
    frickeGL M * SpecialLinearGroup.mapGL ℝ (lowerSL (-((R : ℤ) * j))) =
      twistTranslate (j * (1 / p)) * frickeGL M := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun h => NeZero.ne M (by rw [hM, h, zero_mul])
  have hM' : (M : ℝ) = p * R := by exact_mod_cast hM
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_frickeGL, twistTranslate_val,
    SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe, coe_lowerSL]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hM']
  field_simp

-- A new form of level `M = p R` is orthogonal to the functions invariant under `Γ₀(M e)`,
-- `p ∤ e`, and under translation by `1 / p`.
private lemma pair_eq_zero_of_mem_new_of_Gamma0_of_period {M R p e : ℕ} [NeZero M] (hp : p.Prime)
    (hM : M = p * R) (he : ¬ p ∣ e) {f : CuspForm (Gamma0 M) 2}
    (hf : f ∈ newSubmoduleGamma0 M 2) {ψ : ℍ → ℂ} (hψ : Adm ψ)
    (hinv : ∀ γ ∈ Gamma0 (M * e), ψ ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ γ = ψ)
    (hper : ψ ∣[(2 : ℤ)] twistTranslate (1 / p) = ψ) :
    pair ⇑f ψ = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hf' := fricke_mem_newSubmoduleGamma0 hf
  have hc : ((p : ℤ) * R) ∣ (R : ℤ) - R := by simp
  have hT : ∀ j : ℕ, ⇑(fricke M 2 f) ∣[(2 : ℤ)]
      SpecialLinearGroup.mapGL ℝ (lowerSL (-((R : ℤ) * j))) =
        (⇑f ∣[(2 : ℤ)] twistTranslate (j * (1 / p))) ∣[(2 : ℤ)] frickeGL M := fun j => by
    rw [coe_fricke, ← SlashAction.slash_mul, frickeGL_mul_lowerSL hM, SlashAction.slash_mul]
  have hψT := slash_twistTranslate_natCast_mul hper
  by_cases hpR : p ∣ R
  · refine pair_eq_zero_of_sum_slash (adm_cuspForm f) hψ
      (fun j : Fin p => twistTranslate ((j : ℕ) * (1 / p)))
      (fun _ => isRat_twistTranslate _) ?_ fun j => hψT j
    have h := sum_slash_lowerSL_eq_zero_of_dvd hp hM hpR hf' hc
    simp only [hT] at h
    rw [← SlashAction.sum_slash] at h
    exact (SlashAction.slash_eq_zero_iff _ _ _).1 h
  · obtain ⟨x, y, hxy⟩ : IsCoprime (p : ℤ) ((R * e : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h =>
        ((Nat.Prime.dvd_mul hp).1 h).elim hpR he)
    push_cast at hxy
    let δ : SL(2, ℤ) := ⟨!![1, (e : ℤ) * y; -(R : ℤ), x * p], by
      rw [det_fin_two_of]; linear_combination hxy⟩
    have hδ : δ ∈ Gamma0 R := by
      rw [Gamma0_mem]
      change ((-(R : ℤ) : ℤ) : ZMod R) = 0
      simp
    have hμ : lowerSL (-((M : ℤ) * e * y)) ∈ Gamma0 (M * e) :=
      lowerSL_mem ⟨-y, by push_cast; ring⟩
    have hmul : frickeGL M * SpecialLinearGroup.mapGL ℝ δ = twistTranslate (1 / p) *
        SpecialLinearGroup.mapGL ℝ (lowerSL (-((M : ℤ) * e * y))) * frickeGL M := by
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
      have hM' : (M : ℝ) = p * R := by exact_mod_cast hM
      have hxy' : (x : ℝ) * p + y * (R * e) = 1 := by exact_mod_cast hxy
      have hδv : ((SpecialLinearGroup.mapGL ℝ δ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
          !![1, (e : ℝ) * y; -(R : ℝ), x * p] := by
        rw [val_mapGL]
        simp [δ]
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, Units.val_mul, val_frickeGL, twistTranslate_val,
        val_mapGL_lowerSL, hδv, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
      push_cast
      have h1 : 1 / (p : ℝ) * M = R := by rw [hM']; field_simp
      exact mat_congr (by linear_combination -h1) (by linear_combination -hxy' - e * y * h1)
        (by ring) (by ring)
    refine pair_eq_zero_of_sum_slash (ι := Option (Fin p)) (adm_cuspForm f) hψ
      (fun o => o.elim (twistTranslate (1 / p) *
        SpecialLinearGroup.mapGL ℝ (lowerSL (-((M : ℤ) * e * y)))) fun j =>
        twistTranslate ((j : ℕ) * (1 / p)))
      (by
        rintro (_ | j)
        exacts [(isRat_twistTranslate _).mul (isRat_mapGL _), isRat_twistTranslate _]) ?_
      (by
        rintro (_ | j)
        · change ψ ∣[(2 : ℤ)] (_ * _) = ψ
          rw [SlashAction.slash_mul, hper, hinv _ hμ]
        · exact hψT j)
    have h := sum_slash_lowerSL_add_eq_zero_of_not_dvd hp hM hpR hf' hc hδ ⟨x, mul_comm _ _⟩
    simp only [hT] at h
    rw [← SlashAction.sum_slash, coe_fricke, ← SlashAction.slash_mul, hmul, SlashAction.slash_mul,
      ← SlashAction.add_slash] at h
    rw [Fintype.sum_option, add_comm]
    exact (SlashAction.slash_eq_zero_iff _ _ _).1 h

private lemma _root_.Nat.Prime.pow_dvd_lcm_iff {p a b n : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hb : b ≠ 0) : p ^ n ∣ a.lcm b ↔ p ^ n ∣ a ∨ p ^ n ∣ b := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb),
    hp.pow_dvd_iff_le_factorization ha, hp.pow_dvd_iff_le_factorization hb,
    Nat.factorization_lcm ha hb, Finsupp.sup_apply, le_sup_iff]

-- A new form of level `M`, with `p` dividing `M` exactly `v + 1` times, is orthogonal to the forms
-- of level `N` with `p ^ (v + 1) ∤ N`.
private lemma pair_eq_zero_of_mem_new_of_level {M N p v : ℕ} [NeZero M] [NeZero N]
    (hp : p.Prime) (hM : p ^ (v + 1) ∣ M) (hM' : ¬ p ^ (v + 2) ∣ M) (hN : ¬ p ^ (v + 1) ∣ N)
    {f : CuspForm (Gamma0 M) 2} (hf : f ∈ newSubmoduleGamma0 M 2) (g : CuspForm (Gamma0 N) 2) :
    pair ⇑f ⇑g = 0 := by
  obtain ⟨R, hR⟩ := (Dvd.intro_left (p ^ v) (pow_succ p v).symm).trans hM
  have hR0 : R ≠ 0 := fun h => NeZero.ne M (by rw [hR, h, mul_zero])
  obtain ⟨e, he⟩ := Nat.dvd_lcm_right N R
  refine pair_eq_zero_of_mem_new_of_Gamma0 hp hR (e := e) ?_ hf (adm_cuspForm g)
    fun γ hγ => slash_mapGL_eq g (Gamma0_le_Gamma0_of_dvd (he ▸ Nat.dvd_lcm_left N R) hγ)
  rintro ⟨e', rfl⟩
  have h1 : p ^ (v + 1) ∣ N.lcm R := hM.trans ⟨e', by rw [he, hR]; ring⟩
  rcases (hp.pow_dvd_lcm_iff (NeZero.ne N) hR0).1 h1 with h | h
  · exact hN h
  · exact hM' (by rw [hR, pow_succ' p (v + 1)]; exact mul_dvd_mul_left p h)

-- A new form of level `M`, with `p` dividing `M` exactly `v + 1` times, is orthogonal to the forms
-- of level `N` with `p ^ (v + 2) ∤ N` which are invariant under translation by `1 / p`.
private lemma pair_eq_zero_of_mem_new_of_period {M N p v : ℕ} [NeZero M] [NeZero N]
    (hp : p.Prime) (hM : p ^ (v + 1) ∣ M) (hM' : ¬ p ^ (v + 2) ∣ M) (hN : ¬ p ^ (v + 2) ∣ N)
    {f : CuspForm (Gamma0 M) 2} (hf : f ∈ newSubmoduleGamma0 M 2) (g : CuspForm (Gamma0 N) 2)
    (hg : ⇑g ∣[(2 : ℤ)] twistTranslate (1 / p) = ⇑g) :
    pair ⇑f ⇑g = 0 := by
  obtain ⟨R, hR⟩ := (Dvd.intro_left (p ^ v) (pow_succ p v).symm).trans hM
  obtain ⟨e, he⟩ := Nat.dvd_lcm_right N M
  refine pair_eq_zero_of_mem_new_of_Gamma0_of_period hp hR (e := e) ?_ hf (adm_cuspForm g)
    (fun γ hγ => slash_mapGL_eq g (Gamma0_le_Gamma0_of_dvd (he ▸ Nat.dvd_lcm_left N M) hγ)) hg
  rintro ⟨e', rfl⟩
  have h1 : p ^ (v + 2) ∣ N.lcm M := by
    rw [he, pow_succ p (v + 1), mul_comm p e', ← mul_assoc]
    exact mul_dvd_mul (hM.mul_right e') dvd_rfl
  exact ((hp.pow_dvd_lcm_iff (NeZero.ne N) (NeZero.ne M)).1 h1).elim hN hM'

-- A form of level prime to `p` which is invariant under translation by `1 / p` is zero.
private lemma eq_zero_of_period {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N)
    (g : CuspForm (Gamma0 N) 2) (hg : ⇑g ∣[(2 : ℤ)] twistTranslate (1 / p) = ⇑g) : g = 0 := by
  obtain ⟨x, y, hxy⟩ : IsCoprime (p : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  let δ : SL(2, ℤ) := ⟨!![x, 1; -(y * N), (p : ℤ)], by
    rw [det_fin_two_of]; linear_combination hxy⟩
  have hδ : δ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    change ((-(y * N) : ℤ) : ZMod N) = 0
    simp
  have hμ : lowerSL (-((N : ℤ) * (p * y))) ∈ Gamma0 N := lowerSL_mem ⟨-(p * y), by ring⟩
  have hmul : SpecialLinearGroup.mapGL ℝ δ * heckeDiagMatrix (p ^ 2) = twistTranslate (1 / p) *
      SpecialLinearGroup.mapGL ℝ (lowerSL (-((N : ℤ) * (p * y)))) *
        GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (p : ℝ) hp0) := by
    have hxy' : (x : ℝ) * p + y * N = 1 := by exact_mod_cast hxy
    have hδv : ((SpecialLinearGroup.mapGL ℝ δ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![(x : ℝ), 1; -(y * N), p] := by
      rw [val_mapGL]
      simp [δ]
    have hsv : ((GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (p : ℝ) hp0) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, p] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.natCast_apply]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, Units.val_mul, val_heckeDiagMatrix hp2, twistTranslate_val,
      val_mapGL_lowerSL, hδv, hsv, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
    push_cast
    have h1 : 1 / (p : ℝ) * (N * (p * y)) = N * y := by field_simp
    have h2 : 1 / (p : ℝ) * p = 1 := by field_simp
    exact mat_congr (by linear_combination (p : ℝ) * hxy' + (p : ℝ) * h1)
      (by linear_combination -h2) (by ring) (by ring)
  -- hence `g(p² τ) p² = g(τ)`
  have hdiag : ⇑g ∣[(2 : ℤ)] heckeDiagMatrix (p ^ 2) = ⇑g := by
    calc ⇑g ∣[(2 : ℤ)] heckeDiagMatrix (p ^ 2)
        = (⇑g ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ δ) ∣[(2 : ℤ)] heckeDiagMatrix (p ^ 2) := by
          rw [slash_mapGL_eq g hδ]
      _ = ⇑g := by
          rw [← SlashAction.slash_mul, hmul, SlashAction.slash_mul, SlashAction.slash_mul, hg,
            slash_mapGL_eq g hμ, slash_scalar_natCast]
          simp
  have : NeZero (p ^ 2 * N) := ⟨mul_ne_zero hp2 (NeZero.ne N)⟩
  have hcoeff : ∀ n, qCoeff ⇑g n =
      if p ^ 2 ∣ n then ((p ^ 2 : ℕ) : ℂ) ^ ((2 : ℤ) - 1) * qCoeff ⇑g (n / p ^ 2) else 0 := by
    intro n
    rw [← qCoeff_rescaleLin (M := p ^ 2 * N) dvd_rfl 2 g n, coe_rescaleLin_apply, hdiag]
  have hzero : ∀ n, qCoeff ⇑g n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact CuspFormClass.qExpansion_coeff_zero g one_pos (one_mem_strictPeriods_Gamma0 N)
      · rw [hcoeff]
        split_ifs with h
        · rw [ih _ (Nat.div_lt_self hn (Nat.one_lt_pow two_ne_zero hp.one_lt)), mul_zero]
        · rfl
  refine eq_of_forall_qCoeff_eq (one_mem_strictPeriods_Gamma0 N) fun n => ?_
  rw [hzero, ← zero_smul ℂ g, qCoeff_smul, zero_mul]

/-! ### Removing the coefficients at indices divisible by a prime -/

private lemma hasSum_qCoeff {N : ℕ} (g : CuspForm (Gamma0 N) 2) (τ : ℍ) :
    HasSum (fun n => qCoeff ⇑g n * Function.Periodic.qParam 1 τ ^ n) (g τ) := by
  have hΓ := one_mem_strictPeriods_Gamma0 N
  have : Fact (IsCusp OnePoint.infty (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 N))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  exact ModularForm.hasSum_qExpansion g one_pos hΓ τ

-- For a prime `q`, removing the coefficients at the multiples of `q` gives a form on `Γ₀(N q²)`.
private lemma exists_coe_eq_sub_avgFun {N : ℕ} [NeZero N] {q : ℕ} (hq : q.Prime)
    (g : CuspForm (Gamma0 N) 2) :
    ∃ g' : CuspForm (Gamma0 (N * q ^ 2)) 2, ⇑g' = ⇑g - avgFun q ⇑g := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  have : NeZero (N * q) := ⟨mul_ne_zero (NeZero.ne N) hq.ne_zero⟩
  have : NeZero (N * q ^ 2) := ⟨mul_ne_zero (NeZero.ne N) (pow_ne_zero 2 hq.ne_zero)⟩
  have hN₁ : N ∣ N * q ^ 2 := dvd_mul_right _ _
  have hN₂ : q * (N * q) ∣ N * q ^ 2 := dvd_of_eq (by ring)
  set u := heckeULin 2 (dvd_mul_left q N) (levelInclusionLin (dvd_mul_right N q) 2 g) with hu
  refine ⟨levelInclusionLin hN₁ 2 g - (q : ℂ)⁻¹ • rescaleLin hN₂ 2 u, ?_⟩
  have hΓ := one_mem_strictPeriods_Gamma0 (N * q ^ 2)
  have hcoeff : ∀ n, qCoeff ⇑(levelInclusionLin hN₁ 2 g - (q : ℂ)⁻¹ • rescaleLin hN₂ 2 u) n =
      if ¬ q ∣ n then qCoeff ⇑g n else 0 := by
    intro n
    rw [FunLike.coe_sub, ModularFormClass.qCoeff_sub
      (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos hΓ)
      (ModularFormClass.analyticAt_cuspFunction_zero ((q : ℂ)⁻¹ • rescaleLin hN₂ 2 u) one_pos hΓ),
      qCoeff_smul, qCoeff_rescaleLin, coe_levelInclusionLin_apply]
    by_cases h : q ∣ n
    · rw [ite_eq_left h, ite_eq_right (not_not.2 h), hu, coe_heckeULin_apply,
        qCoeff_heckeU _ (one_mem_strictPeriods_Gamma0 (N * q)) hq.ne_zero,
        coe_levelInclusionLin_apply, coeffHeckeU_apply, Nat.div_mul_cancel h]
      norm_num
      field_simp
      ring
    · rw [ite_eq_right h, ite_eq_left h, mul_zero, sub_zero]
  funext τ
  exact (hasSum_qCoeff _ τ).unique (by
    simpa only [hcoeff] using hasSum_sub_avgFun hq.pos (hasSum_qCoeff g) τ)

private lemma avgFun_eq (q : ℕ) (φ : ℍ → ℂ) : avgFun q φ =
    (q : ℂ)⁻¹ • ∑ b ∈ Finset.range q, φ ∣[(2 : ℤ)] twistTranslate (b * (1 / q)) := by
  funext τ
  rw [avgFun, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [slash_twistTranslate]
  congr 2
  push_cast
  ring

-- Removing the coefficients at the multiples of `q` is self-adjoint for the pairing.
private lemma pair_sub_avgFun {φ ψ : ℍ → ℂ} (hφ : Adm φ) (hψ : Adm ψ) {q : ℕ} (hq : q ≠ 0)
    (h₂ : ψ ∣[(2 : ℤ)] twistTranslate 1 = ψ) :
    pair (φ - avgFun q φ) ψ = pair φ (ψ - avgFun q ψ) := by
  have hT : ∀ (b : ℕ) (χ : ℍ → ℂ), Adm χ → Adm (χ ∣[(2 : ℤ)] twistTranslate (b * (1 / q))) :=
    fun b χ hχ => hχ.slash (isRat_twistTranslate _)
  have hS : ∀ χ : ℍ → ℂ, Adm χ →
      Adm (∑ b ∈ Finset.range q, χ ∣[(2 : ℤ)] twistTranslate (b * (1 / q))) :=
    fun χ hχ => Adm.sum fun b _ => hT b χ hχ
  have hsub : ∀ {χ₁ χ₂ χ₃ : ℍ → ℂ}, Adm χ₁ → Adm χ₂ → Adm χ₃ →
      pair (χ₁ - χ₂) χ₃ = pair χ₁ χ₃ - pair χ₂ χ₃ := fun h₁ h₂ h₃ => by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ, pair_add_left h₁ (h₂.const_smul _) h₃,
      pair_smul_left h₂ h₃]
    simp [sub_eq_add_neg]
  have hinvq : starRingEnd ℂ (q : ℂ)⁻¹ = (q : ℂ)⁻¹ := by simp
  have key : ∑ b ∈ Finset.range q, pair (φ ∣[(2 : ℤ)] twistTranslate (b * (1 / q))) ψ =
      ∑ b ∈ Finset.range q, pair φ (ψ ∣[(2 : ℤ)] twistTranslate (b * (1 / q))) := by
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq
    have hmove : ∀ b ∈ Finset.range q, pair (φ ∣[(2 : ℤ)] twistTranslate (b * (1 / q))) ψ =
        pair φ (ψ ∣[(2 : ℤ)] twistTranslate ((q - 1 - b + 1 : ℕ) * (1 / q))) := by
      intro b hb
      rw [← pair_slash_slash hφ (hT (q - 1 - b + 1) ψ hψ)
        (isRat_twistTranslate ((b : ℚ) * (1 / q))), slash_twistTranslate_slash,
        show ((q - 1 - b + 1 : ℕ) * (1 / q) + b * (1 / q) : ℚ) = 1 by
          rw [show q - 1 - b + 1 = q - b by have := Finset.mem_range.1 hb; omega,
            Nat.cast_sub (Finset.mem_range.1 hb).le]
          field_simp
          ring, h₂]
    rw [Finset.sum_congr rfl hmove, Finset.sum_range_reflect
      (fun b => pair φ (ψ ∣[(2 : ℤ)] twistTranslate ((b + 1 : ℕ) * (1 / q)))) q]
    have h := (Finset.sum_range_succ' (fun b : ℕ =>
      pair φ (ψ ∣[(2 : ℤ)] twistTranslate (b * (1 / q)))) q).symm.trans (Finset.sum_range_succ _ _)
    have hend : pair φ (ψ ∣[(2 : ℤ)] twistTranslate ((q : ℕ) * (1 / q))) =
        pair φ (ψ ∣[(2 : ℤ)] twistTranslate ((0 : ℕ) * (1 / q))) := by
      rw [mul_one_div_cancel hq0, h₂, Nat.cast_zero, zero_mul]
      congr 1
      exact (slash_twistTranslate_eq_iff.2 fun τ => by simp).symm
    rw [hend] at h
    exact add_right_cancel h
  rw [hsub hφ (by rw [avgFun_eq]; exact (hS φ hφ).const_smul _) hψ, avgFun_eq, avgFun_eq,
    pair_conj_symm hφ (hψ.sub ((hS ψ hψ).const_smul _)),
    hsub hψ ((hS ψ hψ).const_smul _) hφ, map_sub, ← pair_conj_symm hφ hψ,
    ← pair_conj_symm hφ ((hS ψ hψ).const_smul _), pair_smul_left (hS φ hφ) hψ,
    pair_smul_right hφ (hS ψ hψ), hinvq, pair_sum_left _ (fun b _ => hT b φ hφ) hψ, key,
    pair_sum_right _ hφ fun b _ => hT b ψ hψ]

private lemma slash_twistTranslate_one {N : ℕ} (g : CuspForm (Gamma0 N) 2) :
    ⇑g ∣[(2 : ℤ)] twistTranslate 1 = ⇑g :=
  slash_twistTranslate_eq_iff.2 fun τ => by
    rw [Rat.cast_one]
    exact SlashInvariantForm.vAdd_apply_of_mem_strictPeriods g τ (one_mem_strictPeriods_Gamma0 N)

-- Removing the coefficients at the multiples of the members of `l`.
private noncomputable def depl (l : List ℕ) (φ : ℍ → ℂ) : ℍ → ℂ :=
  l.foldr (fun q G => G - avgFun q G) φ

private lemma depl_cons (q : ℕ) (l : List ℕ) (φ : ℍ → ℂ) :
    depl (q :: l) φ = depl l φ - avgFun q (depl l φ) := rfl

-- `depl l g` is a form of some level `N'`; every power of a prime outside `l` that divides `N'`
-- divides the level of `g`.
private lemma exists_coe_eq_depl {N : ℕ} [NeZero N] (g : CuspForm (Gamma0 N) 2) (l : List ℕ)
    (hl : ∀ q ∈ l, q.Prime) :
    ∃ (N' : ℕ) (_ : NeZero N') (g' : CuspForm (Gamma0 N') 2), ⇑g' = depl l ⇑g ∧
      ∀ p k : ℕ, p.Prime → p ∉ l → p ^ k ∣ N' → p ^ k ∣ N := by
  induction l with
  | nil => exact ⟨N, inferInstance, g, rfl, fun _ _ _ _ h => h⟩
  | cons q l ih =>
    obtain ⟨N', hN', g', hg', h⟩ := ih fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')
    have hq := hl q List.mem_cons_self
    obtain ⟨g'', hg''⟩ := exists_coe_eq_sub_avgFun hq g'
    refine ⟨N' * q ^ 2, ⟨mul_ne_zero hN'.1 (pow_ne_zero 2 hq.ne_zero)⟩, g'', ?_,
      fun p k hp hpl hk => ?_⟩
    · rw [hg'', hg', depl_cons]
    · rw [List.mem_cons, not_or] at hpl
      refine h p k hp hpl.2 (Nat.Coprime.dvd_of_dvd_mul_right ?_ hk)
      exact Nat.Coprime.pow k 2 ((Nat.coprime_primes hp hq).2 hpl.1)

private lemma qCoeff_of_coe_eq_depl {N N' : ℕ} {g : CuspForm (Gamma0 N) 2}
    {g' : CuspForm (Gamma0 N') 2} {l : List ℕ} (hl : ∀ q ∈ l, q.Prime) (h : ⇑g' = depl l ⇑g)
    (n : ℕ) : qCoeff ⇑g' n = if ∀ q ∈ l, ¬ q ∣ n then qCoeff ⇑g n else 0 := by
  refine (UpperHalfPlane.qExpansion_coeff_unique (f := g') one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero g' one_pos (one_mem_strictPeriods_Gamma0 N'))
    (c := fun n => if ∀ q ∈ l, ¬ q ∣ n then qCoeff ⇑g n else 0) (fun τ => ?_) n).symm
  rw [h]
  exact hasSum_foldr_sub_avgFun g (one_mem_strictPeriods_Gamma0 N) l (fun q hq => (hl q hq).pos) τ

-- If `f` is orthogonal to a class of functions stable under removing the coefficients at the
-- multiples of each `q ∈ l`, then so is `depl l f`.
private lemma pair_depl_eq_zero {M : ℕ} [NeZero M] (f : CuspForm (Gamma0 M) 2) (l : List ℕ)
    (hl : ∀ q ∈ l, q.Prime) (P : (ℍ → ℂ) → Prop)
    (hP : ∀ φ, P φ → Adm φ ∧ φ ∣[(2 : ℤ)] twistTranslate 1 = φ)
    (hstep : ∀ φ, P φ → ∀ q ∈ l, P (φ - avgFun q φ)) (h0 : ∀ φ, P φ → pair ⇑f φ = 0) :
    ∀ φ, P φ → pair (depl l ⇑f) φ = 0 := by
  induction l with
  | nil => exact h0
  | cons q l ih =>
    intro φ hφ
    have hl' := fun q' hq' => hl q' (List.mem_cons_of_mem q hq')
    obtain ⟨M', _, f', hf', -⟩ := exists_coe_eq_depl f l hl'
    rw [depl_cons, ← hf', pair_sub_avgFun (adm_cuspForm f') (hP φ hφ).1
      (hl q List.mem_cons_self).ne_zero (hP φ hφ).2, hf']
    exact ih hl' (fun ψ hψ q' hq' => hstep ψ hψ q' (List.mem_cons_of_mem q hq')) _
      (hstep φ hφ q List.mem_cons_self)

-- A form whose coefficients vanish off the multiples of `p` is invariant under translation by
-- `1 / p`.
private lemma slash_twistTranslate_eq_of_qCoeff {N p : ℕ} (hp : p ≠ 0) (g : CuspForm (Gamma0 N) 2)
    (hg : ∀ n, ¬ p ∣ n → qCoeff ⇑g n = 0) : ⇑g ∣[(2 : ℤ)] twistTranslate (1 / p) = ⇑g := by
  rw [slash_twistTranslate_eq_iff]
  intro τ
  refine (hasSum_qCoeff g _).unique ?_
  convert hasSum_qCoeff g τ using 2 with n
  by_cases h : p ∣ n
  · obtain ⟨m, rfl⟩ := h
    congr 1
    rw [coe_vadd, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨m, ?_⟩
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
    push_cast
    field_simp
    ring
  · rw [hg n h, zero_mul, zero_mul]

/-! ### Coefficients away from a finite set of primes -/

private lemma IsGamma0Newform.qCoeff_mul_prime {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2}
    (hf : IsGamma0Newform f) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (m : ℕ) :
    qCoeff ⇑f (m * ℓ) + (if ℓ ∣ m then (ℓ : ℂ) ^ ((2 : ℤ) - 1) * qCoeff ⇑f (m / ℓ) else 0) =
      qCoeff ⇑f ℓ * qCoeff ⇑f m := by
  have h := congrArg (fun F : CuspForm (Gamma0 N) 2 => qCoeff ⇑F m) (hf.2.2 ℓ hℓ hℓN)
  rwa [coe_heckeTLin_apply, qCoeff_heckeT _ (one_mem_strictPeriods_Gamma0 N) hℓ.ne_zero,
    coeffHeckeT_apply, qCoeff_smul] at h

-- Two newforms with equal coefficients at the primes outside a finite set `S` containing the prime
-- factors of both levels have equal coefficients at every index prime to `S`.
private lemma qCoeff_eq_of_forall_prime {M N : ℕ} [NeZero M] [NeZero N]
    {f : CuspForm (Gamma0 M) 2} {g : CuspForm (Gamma0 N) 2} (hf : IsGamma0Newform f)
    (hg : IsGamma0Newform g) {S : Finset ℕ} (hM : ∀ p, p.Prime → p ∣ M → p ∈ S)
    (hN : ∀ p, p.Prime → p ∣ N → p ∈ S)
    (hS : ∀ p, p.Prime → p ∉ S → qCoeff ⇑f p = qCoeff ⇑g p) (n : ℕ)
    (hn : ∀ p ∈ S, ¬ p ∣ n) : qCoeff ⇑f n = qCoeff ⇑g n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_trichotomy n 1 with hlt | rfl | hgt
    · obtain rfl : n = 0 := by omega
      exact (CuspFormClass.qExpansion_coeff_zero f one_pos (one_mem_strictPeriods_Gamma0 M)).trans
        (CuspFormClass.qExpansion_coeff_zero g one_pos (one_mem_strictPeriods_Gamma0 N)).symm
    · rw [hf.2.1, hg.2.1]
    · obtain ⟨ℓ, hℓ, m, rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
      have hℓS : ℓ ∉ S := fun h => hn ℓ h (dvd_mul_right ℓ m)
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hgt
      have hlt : m < ℓ * m := lt_mul_left (Nat.pos_of_ne_zero hm0) hℓ.one_lt
      have h1 := hf.qCoeff_mul_prime hℓ (fun h => hℓS (hM ℓ hℓ h)) m
      have h2 := hg.qCoeff_mul_prime hℓ (fun h => hℓS (hN ℓ hℓ h)) m
      have hm := ih m hlt fun p hp h => hn p hp (h.mul_left ℓ)
      rw [mul_comm ℓ m]
      by_cases hd : ℓ ∣ m
      · have hm' := ih (m / ℓ) ((Nat.div_le_self m ℓ).trans_lt hlt) fun p hp h =>
          hn p hp ((h.trans (Nat.div_dvd_of_dvd hd)).mul_left ℓ)
        rw [ite_eq_left hd] at h1 h2
        rw [hS ℓ hℓ hℓS, hm, hm'] at h1
        exact add_right_cancel (h1.trans h2.symm)
      · rw [ite_eq_right hd, add_zero] at h1 h2
        rw [h1, h2, hS ℓ hℓ hℓS, hm]

/-! ### Comparison of the levels -/

private lemma sub_avgFun_slash_twistTranslate {φ : ℍ → ℂ} {x : ℚ}
    (h : φ ∣[(2 : ℤ)] twistTranslate x = φ) (q : ℕ) :
    (φ - avgFun q φ) ∣[(2 : ℤ)] twistTranslate x = φ - avgFun q φ := by
  rw [slash_twistTranslate_eq_iff] at h ⊢
  intro τ
  simp only [Pi.sub_apply, avgFun, h]
  congr 2
  exact Finset.sum_congr rfl fun b _ => by rw [vadd_comm, h]

-- If the coefficients of `f` and `g` agree at the indices prime to `S`, then removing the
-- coefficients divisible by a prime of `S` other than `p` leaves two forms whose difference is
-- invariant under translation by `1 / p`.
private lemma exists_depl_eq_add {M N p : ℕ} [NeZero M] [NeZero N] (f : CuspForm (Gamma0 M) 2)
    (g : CuspForm (Gamma0 N) 2) {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    (h : ∀ n, (∀ q ∈ S, ¬ q ∣ n) → qCoeff ⇑f n = qCoeff ⇑g n) (hp : p.Prime) :
    ∃ (M' N' K : ℕ) (_ : NeZero M') (_ : NeZero N') (_ : NeZero K) (F : CuspForm (Gamma0 M') 2)
      (G : CuspForm (Gamma0 N') 2) (H : CuspForm (Gamma0 K) 2),
      ⇑F = depl (S.erase p).toList ⇑f ∧ ⇑G = depl (S.erase p).toList ⇑g ∧ ⇑F = ⇑G + ⇑H ∧
      ⇑H ∣[(2 : ℤ)] twistTranslate (1 / p) = ⇑H ∧
      (∀ k, p ^ k ∣ N' → p ^ k ∣ N) ∧ ∀ k, p ^ k ∣ K → p ^ k ∣ M ∨ p ^ k ∣ N := by
  have hl : ∀ q ∈ (S.erase p).toList, q.Prime := fun q hq =>
    hS q (Finset.mem_of_mem_erase (Finset.mem_toList.1 hq))
  have hpl : p ∉ (S.erase p).toList := fun hq =>
    Finset.notMem_erase p S (Finset.mem_toList.1 hq)
  obtain ⟨M', hM'0, F, hF, hM'⟩ := exists_coe_eq_depl f _ hl
  obtain ⟨N', hN'0, G, hG, hN'⟩ := exists_coe_eq_depl g _ hl
  have hK : NeZero (M'.lcm N') := ⟨Nat.lcm_ne_zero hM'0.1 hN'0.1⟩
  have hcoe : ⇑(levelInclusionLin (Nat.dvd_lcm_left M' N') 2 F -
      levelInclusionLin (Nat.dvd_lcm_right M' N') 2 G) = ⇑F - ⇑G := by
    rw [FunLike.coe_sub, coe_levelInclusionLin_apply, coe_levelInclusionLin_apply]
  refine ⟨M', N', M'.lcm N', hM'0, hN'0, hK, F, G, _, hF, hG,
    by rw [hcoe, add_sub_cancel], slash_twistTranslate_eq_of_qCoeff hp.ne_zero _ fun n hn => ?_,
    fun k => hN' p k hp hpl, fun k hk => ?_⟩
  · rw [hcoe, ModularFormClass.qCoeff_sub
      (ModularFormClass.analyticAt_cuspFunction_zero F one_pos (one_mem_strictPeriods_Gamma0 M'))
      (ModularFormClass.analyticAt_cuspFunction_zero G one_pos (one_mem_strictPeriods_Gamma0 N')),
      qCoeff_of_coe_eq_depl hl hF, qCoeff_of_coe_eq_depl hl hG]
    split_ifs with hq
    · rw [h n fun q hqS => ?_, sub_self]
      by_cases hqp : q = p
      · rwa [hqp]
      · exact hq q (Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hqp, hqS⟩))
    · rw [sub_self]
  · exact ((hp.pow_dvd_lcm_iff hM'0.1 hN'0.1).1 hk).imp (hM' p k hp hpl) (hN' p k hp hpl)

-- Let `f` be a new form of level `M` with `a₁ = 1` and `g` a form of level `N` whose coefficients
-- agree with those of `f` at the indices prime to a finite set of primes. If `p` divides `M`
-- exactly `v + 1` times, then `p ^ (v + 1)` divides `N`.
private lemma not_level_lt {M N p v : ℕ} [NeZero M] [NeZero N] {f : CuspForm (Gamma0 M) 2}
    {g : CuspForm (Gamma0 N) 2} (hf : f ∈ newSubmoduleGamma0 M 2) (hf1 : qCoeff ⇑f 1 = 1)
    {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    (h : ∀ n, (∀ q ∈ S, ¬ q ∣ n) → qCoeff ⇑f n = qCoeff ⇑g n) (hp : p.Prime)
    (hM : p ^ (v + 1) ∣ M) (hM' : ¬ p ^ (v + 2) ∣ M) (hN : ¬ p ^ (v + 1) ∣ N) : False := by
  have hl : ∀ q ∈ (S.erase p).toList, q.Prime := fun q hq =>
    hS q (Finset.mem_of_mem_erase (Finset.mem_toList.1 hq))
  have hql : ∀ {q}, q ∈ (S.erase p).toList → p ≠ q := fun {q} hq hpq =>
    Finset.ne_of_mem_erase (Finset.mem_toList.1 hq) hpq.symm
  obtain ⟨M', N', K, _, _, _, F, G, H, hF, hG, hFGH, hH, hN', hK⟩ :=
    exists_depl_eq_add f g hS h hp
  -- the level at `p` does not grow when the coefficients divisible by `q ≠ p` are removed
  have hgrow : ∀ {q L k : ℕ}, q ∈ (S.erase p).toList → ¬ p ^ k ∣ L → ¬ p ^ k ∣ L * q ^ 2 :=
    fun {q L k} hq hL hk => hL (Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.Coprime.pow k 2 ((Nat.coprime_primes hp (hl q hq)).2 (hql hq))) hk)
  have h1 : pair ⇑F ⇑G = 0 := by
    rw [hF]
    refine pair_depl_eq_zero f _ hl (fun φ => ∃ (L : ℕ) (_ : NeZero L)
      (g' : CuspForm (Gamma0 L) 2), ⇑g' = φ ∧ ¬ p ^ (v + 1) ∣ L) ?_ ?_ ?_ _
      ⟨N', inferInstance, G, rfl, fun hk => hN (hN' _ hk)⟩
    · rintro _ ⟨L, _, g', rfl, -⟩
      exact ⟨adm_cuspForm g', slash_twistTranslate_one g'⟩
    · rintro _ ⟨L, hL0, g', rfl, hL⟩ q hq
      obtain ⟨g'', hg''⟩ := exists_coe_eq_sub_avgFun (hl q hq) g'
      exact ⟨L * q ^ 2, ⟨mul_ne_zero hL0.1 (pow_ne_zero 2 (hl q hq).ne_zero)⟩, g'', hg'',
        hgrow hq hL⟩
    · rintro _ ⟨L, _, g', rfl, hL⟩
      exact pair_eq_zero_of_mem_new_of_level hp hM hM' hL hf g'
  have h2 : pair ⇑F ⇑H = 0 := by
    rw [hF]
    refine pair_depl_eq_zero f _ hl (fun φ => (∃ (L : ℕ) (_ : NeZero L)
      (g' : CuspForm (Gamma0 L) 2), ⇑g' = φ ∧ ¬ p ^ (v + 2) ∣ L) ∧
        φ ∣[(2 : ℤ)] twistTranslate (1 / p) = φ) ?_ ?_ ?_ _
      ⟨⟨K, inferInstance, H, rfl, fun hk => (hK _ hk).elim hM' fun h3 =>
        hN ((pow_dvd_pow p (Nat.le_succ (v + 1))).trans h3)⟩, hH⟩
    · rintro _ ⟨⟨L, _, g', rfl, -⟩, -⟩
      exact ⟨adm_cuspForm g', slash_twistTranslate_one g'⟩
    · rintro _ ⟨⟨L, hL0, g', rfl, hL⟩, hper⟩ q hq
      obtain ⟨g'', hg''⟩ := exists_coe_eq_sub_avgFun (hl q hq) g'
      exact ⟨⟨L * q ^ 2, ⟨mul_ne_zero hL0.1 (pow_ne_zero 2 (hl q hq).ne_zero)⟩, g'', hg'',
        hgrow hq hL⟩, sub_avgFun_slash_twistTranslate hper q⟩
    · rintro _ ⟨⟨L, _, g', rfl, hL⟩, hper⟩
      exact pair_eq_zero_of_mem_new_of_period hp hM hM' hL hf g' hper
  have h3 : F = 0 := eq_zero_of_pair_self (by
    nth_rw 2 [hFGH]
    rw [pair_add_right (adm_cuspForm F) (adm_cuspForm G) (adm_cuspForm H), h1, h2, add_zero])
  have h4 := qCoeff_of_coe_eq_depl hl hF 1
  rw [ite_eq_left fun q hq => (hl q hq).not_dvd_one, hf1, h3, ← zero_smul ℂ F, qCoeff_smul,
    zero_mul] at h4
  exact zero_ne_one h4

private lemma level_dvd {M N : ℕ} [NeZero M] [NeZero N] {f : CuspForm (Gamma0 M) 2}
    {g : CuspForm (Gamma0 N) 2} (hf : f ∈ newSubmoduleGamma0 M 2) (hf1 : qCoeff ⇑f 1 = 1)
    {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    (h : ∀ n, (∀ q ∈ S, ¬ q ∣ n) → qCoeff ⇑f n = qCoeff ⇑g n) : M ∣ N := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_contra hN
  have hk' := (hp.pow_dvd_iff_le_factorization (NeZero.ne M)).1 hk
  obtain ⟨v, hv⟩ : ∃ v, M.factorization p = v + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hN ?_
    rw [h0, Nat.le_zero] at hk'
    simp [hk']
  refine not_level_lt (v := v) hf hf1 hS h hp ?_ ?_ fun h3 => hN ?_
  · rw [hp.pow_dvd_iff_le_factorization (NeZero.ne M), hv]
  · rw [hp.pow_dvd_iff_le_factorization (NeZero.ne M), hv]
    omega
  · exact (pow_dvd_pow p (hv ▸ hk')).trans h3

-- If the coefficients of two forms of level `N` agree at the indices prime to a finite set of
-- primes, then `a_ℓ(f) = a_ℓ(g)` for every prime `ℓ ∤ N`.
private lemma qCoeff_prime_eq {N ℓ : ℕ} [NeZero N] {f g : CuspForm (Gamma0 N) 2} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (h : ∀ n, (∀ q ∈ S, ¬ q ∣ n) → qCoeff ⇑f n = qCoeff ⇑g n)
    (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) : qCoeff ⇑f ℓ = qCoeff ⇑g ℓ := by
  have hl : ∀ q ∈ (S.erase ℓ).toList, q.Prime := fun q hq =>
    hS q (Finset.mem_of_mem_erase (Finset.mem_toList.1 hq))
  obtain ⟨M', N', K, _, _, _, F, G, H, hF, hG, hFGH, hH, -, hK⟩ :=
    exists_depl_eq_add f g hS h hℓ
  have hK' : ¬ ℓ ∣ K := fun hk => by
    have := hK 1 (by rwa [pow_one])
    rw [pow_one, or_self] at this
    exact hℓN this
  have h1 := qCoeff_of_coe_eq_depl hl hF ℓ
  have h2 := qCoeff_of_coe_eq_depl hl hG ℓ
  have hq : ∀ q ∈ (S.erase ℓ).toList, ¬ q ∣ ℓ := fun q hq hd =>
    Finset.ne_of_mem_erase (Finset.mem_toList.1 hq) ((Nat.prime_dvd_prime_iff_eq (hl q hq) hℓ).1 hd)
  rw [ite_eq_left hq] at h1 h2
  rw [← h1, ← h2, hFGH, eq_zero_of_period hℓ hK' H hH, FunLike.coe_zero, add_zero]

/-! ### The theorem -/

/-- **Strong multiplicity one for weight-two newforms.** Let $M,N$ be positive integers.
Let $f,g$ be weight-two cusp forms for $\Gamma_0(M),\Gamma_0(N)$ respectively, each in the
new subspace (orthogonal to the old forms), with first Fourier coefficient $1$ and a Hecke
eigenvector at each prime not dividing its own level. Write $a_n$ for the coefficient of
$q^n$ at infinity, $q=e^{2\pi i z}$. If $a_p(f)=a_p(g)$ for all but finitely many primes $p$,
then $M=N$ and $f=g$ as functions on the upper half-plane. -/
theorem IsGamma0Newform.eq_of_finite_qCoeff_prime_ne
    {M N : ℕ} [NeZero M] [NeZero N] {f : CuspForm (Gamma0 M) 2} {g : CuspForm (Gamma0 N) 2}
    (hf : IsGamma0Newform f) (hg : IsGamma0Newform g)
    (h : {p : ℕ | p.Prime ∧ qCoeff ⇑f p ≠ qCoeff ⇑g p}.Finite) :
    M = N ∧ ⇑f = ⇑g := by
  classical
  set S : Finset ℕ := h.toFinset ∪ M.primeFactors ∪ N.primeFactors with hS
  have hSp : ∀ q ∈ S, q.Prime := by
    intro q hq
    rw [hS, Finset.mem_union, Finset.mem_union] at hq
    rcases hq with (hq | hq) | hq
    · exact (h.mem_toFinset.1 hq).1
    · exact Nat.prime_of_mem_primeFactors hq
    · exact Nat.prime_of_mem_primeFactors hq
  have hcoeff : ∀ n, (∀ q ∈ S, ¬ q ∣ n) → qCoeff ⇑f n = qCoeff ⇑g n :=
    qCoeff_eq_of_forall_prime hf hg
      (fun p hp hpM => Finset.mem_union_left _ (Finset.mem_union_right _
        (Nat.mem_primeFactors.2 ⟨hp, hpM, NeZero.ne M⟩)))
      (fun p hp hpN => Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hp, hpN, NeZero.ne N⟩))
      fun p hp hpS => by
        by_contra hne
        exact hpS (Finset.mem_union_left _ (Finset.mem_union_left _ (h.mem_toFinset.2 ⟨hp, hne⟩)))
  obtain rfl : M = N := Nat.dvd_antisymm (level_dvd hf.1 hf.2.1 hSp hcoeff)
    (level_dvd hg.1 hg.2.1 hSp fun n hn => (hcoeff n hn).symm)
  refine ⟨rfl, ?_⟩
  have hgf := hf.eq_smul_of_mem_newSubmoduleGamma0_of_heckeTLin_eq hg.1 fun ℓ hℓ hℓN => by
    rw [hg.2.2 ℓ hℓ hℓN, qCoeff_prime_eq hSp hcoeff hℓ hℓN]
  rw [hgf, hg.2.1, one_smul]

end CuspForm

end
