/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeOperator
public import MathlibExt.NumberTheory.ModularForms.PeterssonPairing

import MathlibExt.NumberTheory.ModularForms.AtkinLehnerSlash
import MathlibExt.NumberTheory.ModularForms.FrickeGamma0
import MathlibExt.NumberTheory.ModularForms.GammaFundamentalSetIndex
import MathlibExt.NumberTheory.ModularForms.HeckeAdjointGroups
import MathlibExt.NumberTheory.ModularForms.HeckeEigenform
import MathlibExt.NumberTheory.ModularForms.HeckeTpGamma0
import MathlibExt.NumberTheory.ModularForms.NormalizedEigenform
import MathlibExt.NumberTheory.ModularForms.PeterssonPositive

/-!
# Self-adjointness of the Hecke operators `T_p` in every weight

Let `N ≥ 1`, let `k` be an integer and let `p` be a prime not dividing `N`.

* `CuspForm.petersson_heckeTLin_any_weight`: `⟨T_p f, g⟩ = ⟨f, T_p g⟩` for the Petersson pairing of
  cusp forms of weight `k` on `Γ₀(N)`. In weight two this is `CuspForm.petersson_heckeTLin`.
* `CuspForm.conj_eq_self_of_heckeTLin_eq_smul`: an eigenvalue of `T_p` on these forms is real.
* `CuspForm.conj_qExpansion_coeff_of_levelOne`: the Fourier coefficients of a normalized Hecke
  eigenform of weight `k` for `SL(2, ℤ)` are real.

## References

* [J. S. Milne, *Modular Functions and Modular Forms*][milne-mf-v1-31], for level one.

## Proof

Choose integers `a`, `b` with `p a - N b = 1`. The matrix `W = !![p a, b; p N, p]` is an
Atkin–Lehner matrix at level `N p`, and each representative of `T_p` is `δ W γ` with
`δ, γ ∈ Γ₀(N)`. The group `±Γ(N p)` is normal in `SL(2, ℤ)`, so over its fundamental set the
integral of `petersson f (T_p g)` is that of `petersson f (g ∣ W)`, times the number of
representatives. Now `W² = γ₀ p` with `γ₀ ∈ Γ₀(N p)`, so `petersson (f ∣ W) g` is the composite of
`petersson f (g ∣ W)` with the action of `W`. As `W` normalizes `Γ₀(N p)`, these two functions have
the same integral, and exchanging `f` and `g` gives the adjointness.
-/

@[expose] public section

open MeasureTheory UpperHalfPlane Matrix CongruenceSubgroup ModularForm
open scoped MatrixGroups Pointwise

namespace ModularForm.AtkinLehnerDatum

variable {M q : ℕ} [NeZero M]

-- An identity of integral matrices with `W`, read in `GL (Fin 2) ℝ`.
private lemma alGL_mul_eq (W : AtkinLehnerDatum M q) {γ δ : SL(2, ℤ)}
    (h : W.mat * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * W.mat) :
    W.alGL * SpecialLinearGroup.mapGL ℝ γ = SpecialLinearGroup.mapGL ℝ δ * W.alGL := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, alGL_coe, SpecialLinearGroup.mapGL_coe_matrix,
    SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe,
    SpecialLinearGroup.map_apply_coe, ← Matrix.map_mul, ← Matrix.map_mul, h]

-- `W` conjugates `Γ₀(M)` into itself.
private lemma exists_alGL_mul_eq (W : AtkinLehnerDatum M q) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 M) : ∃ δ ∈ Gamma0 M,
      W.alGL * SpecialLinearGroup.mapGL ℝ γ = SpecialLinearGroup.mapGL ℝ δ * W.alGL := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (Gamma0_mem.1 hγ)
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := (det_fin_two _).symm.trans γ.2
  rw [hc, W.hM_int] at hdet
  have hb := W.bezout
  refine ⟨⟨!![q * W.a * γ 0 0 + W.b * q * W.R * c - W.R * (q * W.a * γ 0 1 + W.b * γ 1 1),
      -(W.a * W.b * γ 0 0) - W.b ^ 2 * W.R * c + W.a * (q * W.a * γ 0 1 + W.b * γ 1 1);
      M * (γ 0 0 + q * c - W.R * γ 0 1 - γ 1 1),
      -(W.b * W.R * (γ 0 0 + q * c)) + q * W.a * (W.R * γ 0 1 + γ 1 1)], ?_⟩, ?_, W.alGL_mul_eq ?_⟩
  · rw [det_fin_two_of, W.hM_int]
    linear_combination (q * W.a - W.R * W.b) ^ 2 * hdet + (q * W.a - W.R * W.b + 1) * hb
  · exact Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨_, rfl⟩)
  · have hc' : γ 1 0 = q * W.R * c := by rw [hc, W.hM_int]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat, Matrix.mul_apply, Fin.sum_univ_two, hc', W.hM_int]
    · linear_combination -(q * W.a * γ 0 0 + W.b * q * W.R * c) * hb
    · linear_combination -(q * W.a * γ 0 1 + W.b * γ 1 1) * hb
    · linear_combination -(q * W.R * (γ 0 0 + q * c)) * hb
    · linear_combination -(q * (W.R * γ 0 1 + γ 1 1)) * hb

-- `W² = q γ` with `γ ∈ Γ₀(M)`.
private lemma exists_alGL_mul_alGL_self (W : AtkinLehnerDatum M q) :
    ∃ γ ∈ Gamma0 M, W.alGL * W.alGL = SpecialLinearGroup.mapGL ℝ γ *
      GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (q : ℝ) (by exact_mod_cast W.q_pos.ne')) := by
  have hb := W.bezout
  refine ⟨⟨!![q * W.a ^ 2 + W.b * W.R, W.b * (W.a + 1); M * (W.a + 1), W.R * W.b + q], ?_⟩, ?_, ?_⟩
  · rw [det_fin_two_of, W.hM_int]
    linear_combination (q * W.a - W.R * W.b + 1) * hb
  · exact Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨_, rfl⟩)
  · refine Units.ext ?_
    have hM : (M : ℝ) = q * W.R := by exact_mod_cast W.hM
    rw [Units.val_mul, Units.val_mul, alGL_coe, show ((GeneralLinearGroup.scalar (Fin 2)
      (Units.mk0 (q : ℝ) (by exact_mod_cast W.q_pos.ne')) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = Matrix.scalar (Fin 2) (q : ℝ) from rfl]
    change _ = ((!![q * W.a ^ 2 + W.b * W.R, W.b * (W.a + 1); M * (W.a + 1), W.R * W.b + q] :
      Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℝ)) * _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.natCast_apply, hM] <;> ring

-- `W` conjugates `Γ₀(M)` onto itself.
private lemma exists_alGL_mul_eq' (W : AtkinLehnerDatum M q) {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma0 M) :
    ∃ γ ∈ Gamma0 M,
      W.alGL * SpecialLinearGroup.mapGL ℝ γ = SpecialLinearGroup.mapGL ℝ δ * W.alGL := by
  obtain ⟨γ₀, hγ₀, h₀⟩ := W.exists_alGL_mul_alGL_self
  obtain ⟨γ, hγ, h⟩ := W.exists_alGL_mul_eq
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hγ₀) hδ) hγ₀)
  refine ⟨γ, hγ, mul_right_cancel (b := W.alGL) ?_⟩
  rw [mul_assoc, ← h, ← mul_assoc, mul_assoc (SpecialLinearGroup.mapGL ℝ δ), h₀, map_mul, map_mul,
    map_inv, mul_assoc (SpecialLinearGroup.mapGL ℝ γ₀), GeneralLinearGroup.scalar_commute]
  group

end ModularForm.AtkinLehnerDatum

namespace CuspForm

section Slash

variable {N p : ℕ} [NeZero (N * p)] {k : ℤ}

private lemma slash_mapGL_eq (f : CuspForm (Gamma0 N) k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ⇑f ∣[k] SpecialLinearGroup.mapGL ℝ γ = ⇑f :=
  SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)

private lemma Gamma0_mul_le (N p : ℕ) : Gamma0 (N * p) ≤ Gamma0 N := fun γ hγ => by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
  exact (Int.natCast_dvd_natCast.2 (Nat.dvd_mul_right N p)).trans hγ

-- `f ∣ W` is invariant under `Γ₀(N p)`.
private lemma slash_alGL_slash (f : CuspForm (Gamma0 N) k) (W : AtkinLehnerDatum (N * p) p)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (N * p)) :
    (⇑f ∣[k] W.alGL) ∣[k] SpecialLinearGroup.mapGL ℝ γ = ⇑f ∣[k] W.alGL := by
  obtain ⟨δ, hδ, h⟩ := W.exists_alGL_mul_eq hγ
  rw [← SlashAction.slash_mul, h, SlashAction.slash_mul, slash_mapGL_eq f (Gamma0_mul_le N p hδ)]

-- `f ∣ W ∣ W = p ^ (k - 2) f`.
private lemma slash_alGL_slash_alGL (f : CuspForm (Gamma0 N) k) (W : AtkinLehnerDatum (N * p) p) :
    (⇑f ∣[k] W.alGL) ∣[k] W.alGL = (p : ℂ) ^ (k - 2) • ⇑f := by
  obtain ⟨γ, hγ, h⟩ := W.exists_alGL_mul_alGL_self
  rw [← SlashAction.slash_mul, h, SlashAction.slash_mul, slash_mapGL_eq f (Gamma0_mul_le N p hγ),
    slash_scalar_natCast]

omit [NeZero (N * p)] in
private lemma petersson_smul_eq {F G : ℍ → ℂ} {γ : SL(2, ℤ)}
    (hF : F ∣[k] SpecialLinearGroup.mapGL ℝ γ = F) (hG : G ∣[k] SpecialLinearGroup.mapGL ℝ γ = G)
    (τ : ℍ) : UpperHalfPlane.petersson k F G (γ • τ) = UpperHalfPlane.petersson k F G τ := by
  rw [← petersson_slash_SL, ModularForm.SL_slash, ModularForm.SL_slash]
  exact congrFun (congrArg₂ (UpperHalfPlane.petersson k) hF hG) τ

-- `petersson (f ∣ W) g` at `τ` is `petersson f (g ∣ W)` at `W τ`.
private lemma petersson_slash_alGL (f g : CuspForm (Gamma0 N) k) (W : AtkinLehnerDatum (N * p) p)
    (τ : ℍ) : UpperHalfPlane.petersson k (⇑f ∣[k] W.alGL) ⇑g τ =
      UpperHalfPlane.petersson k ⇑f (⇑g ∣[k] W.alGL) (W.alGL • τ) := by
  have h := petersson_slash k ⇑f (⇑g ∣[k] W.alGL) W.alGL τ
  have hp : (0 : ℝ) < p := by exact_mod_cast W.q_pos
  rw [slash_alGL_slash_alGL, UpperHalfPlane.σ, W.val_det_alGL, ite_eq_left hp, abs_of_pos hp,
    Complex.ofReal_natCast] at h
  have hp0 : (p : ℂ) ^ (k - 2) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast W.q_pos.ne')
  refine mul_left_cancel₀ hp0 (Eq.trans ?_ h)
  simp only [UpperHalfPlane.petersson, Pi.smul_apply, smul_eq_mul]
  ring

-- Every representative of `T_p` is `δ W γ` with `δ, γ ∈ Γ₀(N)`.
private lemma exists_eq_mul_alGL_mul [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N)
    (W : AtkinLehnerDatum (N * p) p) {a : GL (Fin 2) ℝ} (ha : a ∈ heckeCosetReps p) :
    ∃ δ ∈ Gamma0 N, ∃ γ ∈ Gamma0 N, a =
      SpecialLinearGroup.mapGL ℝ δ * W.alGL * SpecialLinearGroup.mapGL ℝ γ := by
  have haD := (doubleCoset_diag_eq_iUnion hp hpN).symm.subset (Set.mem_iUnion₂.2
    ⟨a, ha, Set.mul_mem_mul (one_mem ((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ))) rfl⟩)
  have hWD := (mem_mul_singleton_mul_iff (Gamma0 N) _ (det_diag_ne_zero hp) W.alGL).2
    ⟨W.mat, (mem_doubleCoset_diag_iff hp hpN _).2 ⟨W.det_mat, by
      have hR : N = W.R := Nat.eq_of_mul_eq_mul_left hp.pos ((mul_comm p N).trans W.hM)
      exact ⟨p, by simp [AtkinLehnerDatum.mat, ← hR, mul_comm]⟩⟩, rfl⟩
  obtain ⟨_, ⟨_, ⟨g₁, hg₁, rfl⟩, _, rfl, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, h⟩ := haD
  obtain ⟨_, ⟨_, ⟨h₁, hh₁, rfl⟩, _, rfl, rfl⟩, _, ⟨h₂, hh₂, rfl⟩, h'⟩ := hWD
  refine ⟨g₁ * h₁⁻¹, Subgroup.mul_mem _ hg₁ (Subgroup.inv_mem _ hh₁), h₂⁻¹ * g₂,
    Subgroup.mul_mem _ (Subgroup.inv_mem _ hh₂) hg₂, ?_⟩
  rw [one_mul] at h
  rw [← h, ← h', map_mul, map_mul, map_inv, map_inv]
  group

end Slash

section Integrals

variable {N p : ℕ} {k : ℤ}

-- `petersson (f ∣ b₁) (g ∣ b₂)` is integrable on the fundamental set of every finite-index
-- subgroup.
private lemma integrableOn_slash [NeZero N] (f g : CuspForm (Gamma0 N) k) {b₁ b₂ : GL (Fin 2) ℝ}
    (h₁ : 0 < b₁.det.val) (h₂ : 0 < b₂.det.val) (K : Subgroup SL(2, ℤ)) [K.FiniteIndex] :
    IntegrableOn (UpperHalfPlane.petersson k (⇑f ∣[k] b₁) (⇑g ∣[k] b₂))
      (gammaFundamentalSet K) := by
  have hbd (f : CuspForm (Gamma0 N) k) {b : GL (Fin 2) ℝ} (hb : 0 < b.det.val) :
      ∃ C, ∀ τ, ‖UpperHalfPlane.petersson k (⇑f ∣[k] b) (⇑f ∣[k] b) τ‖ ≤ C := by
    obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left k
      (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) f f
    refine ⟨‖((|b.det.val| : ℝ) : ℂ) ^ (k - 2)‖ * C, fun τ => ?_⟩
    rw [petersson_slash, norm_mul, UpperHalfPlane.σ, ite_eq_left hb]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have hc (f : CuspForm (Gamma0 N) k) (b : GL (Fin 2) ℝ) : Continuous (⇑f ∣[k] b) := by
    rw [← CuspForm.coe_translate f b]
    exact (CuspForm.translate f b).holo'.continuous
  obtain ⟨C₁, hC₁⟩ := hbd f h₁
  obtain ⟨C₂, hC₂⟩ := hbd g h₂
  refine Measure.integrableOn_of_bounded (M := C₁ + C₂)
    (GammaFundamentalSet.volume_gammaFundamentalSet_lt_top K).ne
    (petersson_continuous k (hc f b₁) (hc g b₂)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => le_trans ?_ (add_le_add (hC₁ τ) (hC₂ τ)))
  simp only [UpperHalfPlane.petersson, norm_mul, Complex.norm_conj]
  nlinarith [mul_nonneg (norm_nonneg ((τ.im : ℂ) ^ k))
    (sq_nonneg (‖(⇑f ∣[k] b₁) τ‖ - ‖(⇑g ∣[k] b₂) τ‖)), mul_nonneg (mul_nonneg
      (norm_nonneg ((⇑f ∣[k] b₁) τ)) (norm_nonneg ((⇑g ∣[k] b₂) τ)))
      (norm_nonneg ((τ.im : ℂ) ^ k))]

-- For a `Γ₀(M)`-invariant function, `γ ∈ SL(2, ℤ)` can be dropped in the integral over the
-- fundamental set of the normal subgroup `±Γ(M)`.
private lemma setIntegral_comp_mapGL_smul {M : ℕ} [NeZero M] (γ : SL(2, ℤ)) {φ : ℍ → ℂ}
    (hφ : ∀ δ ∈ Gamma0 M, ∀ τ : ℍ, φ (δ • τ) = φ τ) :
    ∫ τ in gammaFundamentalSet (CongruenceSubgroup.Gamma M).adjoinNegOne,
        φ (SpecialLinearGroup.mapGL ℝ γ • τ) =
      ∫ τ in gammaFundamentalSet (CongruenceSubgroup.Gamma M).adjoinNegOne, φ τ := by
  have hn := Subgroup.neg_one_mem_adjoinNegOne (CongruenceSubgroup.Gamma M)
  have hN : ((CongruenceSubgroup.Gamma M).adjoinNegOne).Normal := inferInstance
  exact (setIntegral_gammaFundamentalSet_comp_smul hn hn (SpecialLinearGroup.mapGL ℝ γ)
    (fun δ hδ => ⟨_, hN.conj_mem _ hδ γ, by simp [map_mul, mul_assoc]⟩)
    (fun δ hδ => ⟨_, hN.conj_mem _ hδ γ⁻¹, by simp [map_mul, mul_assoc]⟩)
    fun _ h => hφ _ (adjoinNegOne_Gamma_le_Gamma0 dvd_rfl h)).symm

variable [NeZero N] [NeZero (N * p)]

-- `∫ petersson f (T_p g) = #reps • ∫ petersson f (g ∣ W)` over the fundamental set of `±Γ(N p)`.
private lemma setIntegral_petersson_heckeT (hp : p.Prime) (hpN : ¬ p ∣ N)
    (W : AtkinLehnerDatum (N * p) p) (f g : CuspForm (Gamma0 N) k) :
    ∫ τ in gammaFundamentalSet (CongruenceSubgroup.Gamma (N * p)).adjoinNegOne,
        UpperHalfPlane.petersson k ⇑f (ModularForm.heckeT k p ⇑g) τ =
      (heckeCosetReps p).card •
        ∫ τ in gammaFundamentalSet (CongruenceSubgroup.Gamma (N * p)).adjoinNegOne,
          UpperHalfPlane.petersson k ⇑f (⇑g ∣[k] W.alGL) τ := by
  have hpt : UpperHalfPlane.petersson k ⇑f (ModularForm.heckeT k p ⇑g) = fun τ =>
      ∑ a ∈ heckeCosetReps p, UpperHalfPlane.petersson k ⇑f (⇑g ∣[k] a) τ := by
    funext τ
    rw [← sum_heckeCosetReps hp]
    simp only [UpperHalfPlane.petersson, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  have hW : 0 < W.alGL.det.val := by
    rw [W.val_det_alGL]
    exact_mod_cast hp.pos
  have hdet : ∀ a ∈ heckeCosetReps p, 0 < a.det.val := fun a ha => by
    obtain ⟨δ, -, γ, -, rfl⟩ := exists_eq_mul_alGL_mul hp hpN W ha
    simpa [map_mul] using hW
  have hint : ∀ a ∈ heckeCosetReps p, IntegrableOn (UpperHalfPlane.petersson k ⇑f (⇑g ∣[k] a))
      (gammaFundamentalSet (CongruenceSubgroup.Gamma (N * p)).adjoinNegOne) := fun a ha => by
    simpa using integrableOn_slash f g (b₁ := 1) (by simp) (hdet a ha) _
  rw [hpt, integral_finsetSum _ hint, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨δ, hδ, γ, hγ, rfl⟩ := exists_eq_mul_alGL_mul hp hpN W ha
  rw [← setIntegral_comp_mapGL_smul γ (φ := UpperHalfPlane.petersson k ⇑f (⇑g ∣[k] W.alGL))
    fun ε hε => petersson_smul_eq (slash_mapGL_eq f (Gamma0_mul_le N p hε))
      (slash_alGL_slash g W hε)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  beta_reduce
  rw [SlashAction.slash_mul, SlashAction.slash_mul, slash_mapGL_eq g hδ,
    ← show γ • τ = Matrix.SpecialLinearGroup.mapGL ℝ γ • τ from MulAction.compHom_smul_def _ γ τ,
    ← petersson_slash_SL, ModularForm.SL_slash, ModularForm.SL_slash]
  exact congrFun (congrArg (fun F => UpperHalfPlane.petersson k F _) (slash_mapGL_eq f hγ).symm) τ

-- `W` moves across the pairing over the fundamental set of `±Γ(N p)`.
private lemma setIntegral_petersson_slash_alGL (W : AtkinLehnerDatum (N * p) p)
    (f g : CuspForm (Gamma0 N) k) :
    ∫ τ in gammaFundamentalSet (CongruenceSubgroup.Gamma (N * p)).adjoinNegOne,
        UpperHalfPlane.petersson k (⇑f ∣[k] W.alGL) ⇑g τ =
      ∫ τ in gammaFundamentalSet (CongruenceSubgroup.Gamma (N * p)).adjoinNegOne,
        UpperHalfPlane.petersson k ⇑f (⇑g ∣[k] W.alGL) τ := by
  have hle : (CongruenceSubgroup.Gamma (N * p)).adjoinNegOne ≤ Gamma0 (N * p) :=
    adjoinNegOne_Gamma_le_Gamma0 dvd_rfl
  have hn := Subgroup.neg_one_mem_adjoinNegOne (CongruenceSubgroup.Gamma (N * p))
  have hW : 0 < W.alGL.det.val := by
    rw [W.val_det_alGL]
    exact_mod_cast W.q_pos
  have h₁ : ∀ γ ∈ Gamma0 (N * p), ∀ τ : ℍ,
      UpperHalfPlane.petersson k (⇑f ∣[k] W.alGL) ⇑g (γ • τ) =
        UpperHalfPlane.petersson k (⇑f ∣[k] W.alGL) ⇑g τ := fun γ hγ =>
    petersson_smul_eq (slash_alGL_slash f W hγ) (slash_mapGL_eq g (Gamma0_mul_le N p hγ))
  have h₂ : ∀ γ ∈ Gamma0 (N * p), ∀ τ : ℍ,
      UpperHalfPlane.petersson k ⇑f (⇑g ∣[k] W.alGL) (γ • τ) =
        UpperHalfPlane.petersson k ⇑f (⇑g ∣[k] W.alGL) τ := fun γ hγ =>
    petersson_smul_eq (slash_mapGL_eq f (Gamma0_mul_le N p hγ)) (slash_alGL_slash g W hγ)
  rw [setIntegral_gammaFundamentalSet_of_le hle (hle hn) hn h₁
      (by simpa using integrableOn_slash f g (b₂ := 1) hW (by simp) _),
    setIntegral_gammaFundamentalSet_of_le hle (hle hn) hn h₂
      (by simpa using integrableOn_slash f g (b₁ := 1) (by simp) hW _),
    setIntegral_gammaFundamentalSet_comp_smul (hle hn) (hle hn) W.alGL
      (fun _ h => W.exists_alGL_mul_eq h) (fun _ h => W.exists_alGL_mul_eq' h) h₂]
  simp_rw [petersson_slash_alGL f g W]

end Integrals

variable {N : ℕ} [NeZero N]

/-- **The Hecke operators $T_p$ are self-adjoint for the Petersson pairing, in every weight.** Let
$N \ge 1$, let $k$ be an integer, let $p$ be a prime not dividing $N$, and let $f, g$ be cusp forms
of weight $k$ for $\Gamma_0(N)$. Then

$$\langle T_p f, g \rangle = \langle f, T_p g \rangle.$$

Here
$\langle f, g \rangle = \int_{\Gamma_0(N) \backslash \mathbb{H}} \overline{f(\tau)}\, g(\tau)\,
(\operatorname{Im} \tau)^k \, d\mu(\tau)$ with $d\mu = dx \, dy / y^2$ is the Petersson pairing, and
$(T_p f)(\tau) = p^{-1} \sum_{j=0}^{p-1} f((\tau + j)/p) + p^{k-1} f(p\tau)$.

Source: [J. S. Milne, *Modular Functions and Modular Forms* (Theorem 5.23 and Lemma 5.24,
p. 77)][milne-mf-v1-31], at level one. The statement for $\Gamma_0(N)$ and its proof, by an
Atkin–Lehner matrix at level $N p$, are formalized here. -/
theorem petersson_heckeTLin_any_weight (k : ℤ) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N)
    (f g : CuspForm (Gamma0 N) k) :
    petersson (heckeTLin k hp hpN f) g = petersson f (heckeTLin k hp hpN g) := by
  have : NeZero (N * p) := ⟨mul_ne_zero (NeZero.ne N) hp.ne_zero⟩
  obtain ⟨u, v, huv⟩ : IsCoprime (p : ℤ) N :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  let W : AtkinLehnerDatum (N * p) p :=
    { R := N, hM := mul_comm N p, a := u, b := -v, bezout := by linear_combination huv }
  set H := (CongruenceSubgroup.Gamma (N * p)).adjoinNegOne
  have hle : H ≤ Gamma0 N := (adjoinNegOne_Gamma_le_Gamma0 dvd_rfl).trans (Gamma0_mul_le N p)
  have hn : (-1 : SL(2, ℤ)) ∈ H := Subgroup.neg_one_mem_adjoinNegOne _
  have key (f g : CuspForm (Gamma0 N) k) : H.relIndex (Gamma0 N) •
      petersson f (heckeTLin k hp hpN g) = (heckeCosetReps p).card •
        ∫ τ in gammaFundamentalSet H, UpperHalfPlane.petersson k ⇑f (⇑g ∣[k] W.alGL) τ := by
    rw [petersson_eq_integral, ← setIntegral_gammaFundamentalSet_of_le hle (hle hn) hn
      (fun γ hγ => petersson_smul_eq (slash_mapGL_eq f hγ) (slash_mapGL_eq _ hγ))
      (petersson_eq_integral_gammaFundamentalSet f _).1]
    exact setIntegral_petersson_heckeT hp hpN W f g
  have hr : (H.relIndex (Gamma0 N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2
    (left_ne_zero_of_mul (Subgroup.relIndex_mul_index hle ▸ Subgroup.FiniteIndex.index_ne_zero))
  refine mul_left_cancel₀ hr ?_
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, key f g, petersson_conj_symm, ← map_nsmul, key g f, map_nsmul,
    ← integral_conj]
  simp_rw [← UpperHalfPlane.petersson_symm]
  rw [setIntegral_petersson_slash_alGL]

/-- **Hecke eigenvalues away from the level are real.** Let $N \ge 1$, let $k$ be an integer, let
$p$ be a prime not dividing $N$, and let $f \ne 0$ be a cusp form of weight $k$ for $\Gamma_0(N)$
with $T_p f = a f$ for a complex number $a$. Then $\bar a = a$, so $a$ is real. The form $f$ need
not be normalized, and need not be an eigenvector of any other Hecke operator.

Source: [J. S. Milne, *Modular Functions and Modular Forms* (Corollary 5.6, p. 69)][milne-mf-v1-31],
at level one. The statement for $\Gamma_0(N)$ is formalized here, from the self-adjointness of
$T_p$ and the positivity of $\langle f, f \rangle$. -/
theorem conj_eq_self_of_heckeTLin_eq_smul {k : ℤ} {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N)
    {f : CuspForm (Gamma0 N) k} (hf : f ≠ 0) {a : ℂ} (h : heckeTLin k hp hpN f = a • f) :
    starRingEnd ℂ a = a := by
  have key := petersson_heckeTLin_any_weight k hp hpN f f
  rw [h, petersson_smul_left, petersson_smul_right] at key
  refine mul_right_cancel₀ (fun h0 => ?_) key
  have hpos := (petersson_self_pos hf).2
  rw [h0, Complex.zero_re] at hpos
  exact hpos.false

omit [NeZero N] in
/-- **The Fourier coefficients of a normalized Hecke eigenform of level one are real.** Let $k$ be
an integer and let $f = \sum_{n \ge 0} a_n q^n$, with $q = e^{2\pi i z}$, be a cusp form of weight
$k$ for $\mathrm{SL}_2(\mathbb{Z})$ with $a_1 = 1$ and $T_p f = a_p f$ for every prime $p$, where
$(T_p f)(z) = p^{-1} \sum_{j=0}^{p-1} f((z + j)/p) + p^{k-1} f(pz)$. Then $\overline{a_n} = a_n$ for
every $n \ge 0$, so all the $a_n$ are real.

Source: [J. S. Milne, *Modular Functions and Modular Forms* (Corollary 5.6, p. 69)][milne-mf-v1-31].
The statement for all the coefficients is formalized here, from the case of the primes and the
Hecke relations. -/
theorem conj_qExpansion_coeff_of_levelOne {k : ℤ} {f : CuspForm 𝒮ℒ k}
    (h1 : (qExpansion 1 f).coeff 1 = 1)
    (hT : ∀ p : ℕ, p.Prime → ModularForm.heckeT k p ⇑f = (qExpansion 1 f).coeff p • ⇑f) (n : ℕ) :
    starRingEnd ℂ ((qExpansion 1 f).coeff n) = (qExpansion 1 f).coeff n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL, map_zero]
  let g : CuspForm (Gamma0 1) k := f.restrict (Subgroup.map_le_range _ _)
  have hg : g ≠ 0 := fun h => by
    have hf : ⇑f = 0 := congrArg DFunLike.coe h
    rw [hf, qExpansion_zero, map_zero] at h1
    exact zero_ne_one h1
  have hreal (p : ℕ) (hp : p.Prime) :
      starRingEnd ℂ ((qExpansion 1 f).coeff p) = (qExpansion 1 f).coeff p :=
    conj_eq_self_of_heckeTLin_eq_smul (N := 1) hp (fun h => hp.ne_one (Nat.dvd_one.mp h)) hg
      (DFunLike.coe_injective (hT p hp))
  have hcoeff (p : ℕ) (hp : p.Prime) := (ModularFormClass.heckeT_eq_smul_iff f
    one_mem_strictPeriods_SL hp.ne_zero _).mp (hT p hp)
  simp only [funext (ModularFormClass.qCoeff_eq ⇑f)] at hcoeff
  refine sub_eq_zero.mp (ModularForm.eq_zero_of_coeffHecke_eigen_of_apply_one_eq_zero k 1
    (fun m => starRingEnd ℂ ((qExpansion 1 f).coeff m) - (qExpansion 1 f).coeff m)
    (fun p => (qExpansion 1 f).coeff p) (fun p hp _ m => ?_)
    (fun p hp hp1 => absurd (Nat.dvd_one.mp hp1) hp.ne_one) (by simp [h1]) n hn)
  have h := hcoeff p hp m
  have h' := congrArg (starRingEnd ℂ) h
  rw [map_mul, hreal p hp] at h'
  simp only [coeffHeckeT_apply] at h h' ⊢
  split_ifs at h h' ⊢ <;> simp only [map_add, map_mul, map_zpow₀, map_natCast, map_zero] at h' <;>
    linear_combination h' - h

end CuspForm

end
