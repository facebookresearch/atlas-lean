/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.TateLocal

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Algebra.Group.Units
import MathlibExt.NumberTheory.NumberField.AdeleLocallyCompact
import MathlibExt.RingTheory.DedekindDomain.AdicCompletionResidueField

/-!
# Tate's local functional equation at a finite place

The normalized zeta integrals of a character and its inverse satisfy Tate's local
functional equation on the finite-place completion of a number field.
-/

@[expose] public section

noncomputable section

open MeasureTheory IsDedekindDomain
open scoped NumberField Topology

namespace LanglandsTunnell.TateLocal

def tateLaurentSpace (q : ℕ) : Submodule ℂ (ℂ → ℂ) :=
  (Algebra.adjoin ℂ {fun s : ℂ => (q : ℂ) ^ s,
    fun s : ℂ => (q : ℂ) ^ (-s)}).toSubmodule

structure IsTateZetaContinuation (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]
    [LocallyCompactSpace (v.adicCompletion K)]
    (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure]
    (χ : (v.adicCompletion K)ˣ →* ℂˣ) (σ t : ℝ)
    (A : (v.adicCompletion K → ℂ) → ℂ → ℂ) : Prop where
  absolute_convergence : ∀ f ∈ testSpace (v.adicCompletion K), ∀ s : ℂ,
    -σ < s.re →
      Integrable (fun x => f x * MulChar.ofUnitHom χ x * ((modulus x : ℝ) : ℂ) ^ s)
        (ENNReal.ofReal t • mulMeasure μ)
  holomorphic : ∀ f ∈ testSpace (v.adicCompletion K),
    DifferentiableOn ℂ (fun s => (t : ℂ) * localZeta μ f χ s) {s | -σ < s.re}
  normalized_entire : ∀ f ∈ testSpace (v.adicCompletion K), Differentiable ℂ (A f)
  agrees : ∀ f ∈ testSpace (v.adicCompletion K), ∀ s : ℂ,
    -σ < s.re → A f s = (t : ℂ) * localZeta μ f χ s / localLFactorAt K v χ s
  scaled_integral : ∀ f ∈ testSpace (v.adicCompletion K), ∀ s : ℂ,
    -σ < s.re →
      (t : ℂ) * localZeta μ f χ s =
        ∫ x, f x * MulChar.ofUnitHom χ x * ((modulus x : ℝ) : ℂ) ^ s
          ∂(ENNReal.ofReal t • mulMeasure μ)
  l_regular : ∀ s : ℂ, -σ < s.re → localLFactorAt K v χ s ≠ 0
  meromorphic : ∀ f ∈ testSpace (v.adicCompletion K),
    Meromorphic (fun s => A f s * localLFactorAt K v χ s)
  span : Submodule.span ℂ {g | ∃ f ∈ testSpace (v.adicCompletion K), A f = g} =
    tateLaurentSpace (Ideal.absNorm v.asIdeal)
  contains_one : ∃ f ∈ testSpace (v.adicCompletion K), A f = 1

section FinitePlace

open NumberField Filter
open scoped NNReal ENNReal Pointwise WithZero

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

local notation "F" => v.adicCompletion K
local notation "q" => Ideal.absNorm v.asIdeal
local notation "π" => NumberField.AdelicLevel.uniformizerUnit (𝓞 K) K v

private lemma residueCard_gt_one : (1 : ℝ) < q := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

private lemma residueCard_ne_zero : (q : ℂ) ≠ 0 := by
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).pos.ne'

private lemma norm_uniformizer : ‖(π : F)‖ = (q : ℝ)⁻¹ := by
  rw [FinitePlace.norm_def, NumberField.AdelicLevel.valued_uniformizerUnit,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp, zpow_neg_one]
  rfl

private lemma norm_eq_one_iff_valued_eq_one (x : F) : ‖x‖ = 1 ↔ Valued.v x = 1 := by
  rw [FinitePlace.norm_def, ← NNReal.coe_one, NNReal.coe_inj,
    WithZeroMulInt.toNNReal_eq_one_iff]
  exact ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)

private lemma exists_unit_mul_uniformizer (u : Fˣ) :
    ∃ (w : Fˣ) (n : ℤ), ‖(w : F)‖ = 1 ∧ u = w * π ^ n := by
  have hu := (Valuation.ne_zero_iff (Valued.v : Valuation F ℤᵐ⁰)).mpr u.ne_zero
  let n := WithZero.log (Valued.v (u : F))
  refine ⟨u * π ^ n, -n, (norm_eq_one_iff_valued_eq_one v _).2 ?_, ?_⟩
  · simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀,
      NumberField.AdelicLevel.valued_uniformizerUnit]
    conv_lhs => arg 1; rw [← WithZero.exp_log hu]
    rw [← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp [n]
  · rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]

private lemma reciprocal_L_entire (χ : Fˣ →* ℂˣ) :
    Differentiable ℂ (fun s => (localLFactorAt K v χ s)⁻¹) := by
  by_cases hχ : HasConductorExponentAt K v χ 0
  · simp only [localLFactorAt_of_hasConductorExponentAt_zero K v hχ, inv_inv]
    exact (differentiable_const _).sub
      ((differentiable_const _).mul (differentiable_id.neg.const_cpow
        (Or.inl (residueCard_ne_zero v))))
  · simp only [localLFactorAt_of_not_hasConductorExponentAt_zero K v hχ, inv_one]
    exact differentiable_const _

private lemma L_regular (χ : Fˣ →* ℂˣ) {σ : ℝ}
    (hσ : ∀ u : Fˣ, ‖(χ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ σ)
    (hπ : (modulus (π : F) : ℝ) = (q : ℝ)⁻¹) {s : ℂ} (hs : -σ < s.re) :
    localLFactorAt K v χ s ≠ 0 := by
  by_cases hχ : HasConductorExponentAt K v χ 0
  · rw [localLFactorAt_of_hasConductorExponentAt_zero K v hχ, ne_eq, inv_eq_zero, sub_eq_zero]
    intro h
    have hq := residueCard_gt_one v
    have hq₀ := zero_lt_one.trans hq
    have hn := congrArg norm h
    rw [norm_one, norm_mul, hσ, hπ, Real.inv_rpow hq₀.le, ← Real.rpow_neg hq₀.le,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq₀, Complex.neg_re,
      ← Real.rpow_add hq₀] at hn
    exact (ne_of_lt (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))) hn.symm
  · simp [localLFactorAt_of_not_hasConductorExponentAt_zero K v hχ]

local notation "O" => v.adicCompletionIntegers K

private lemma integers_eq_closedBall :
    (O : Set F) = Metric.closedBall 0 1 := by
  ext x
  rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers,
    Metric.mem_closedBall, dist_zero_right, FinitePlace.norm_def, ← NNReal.coe_one,
    NNReal.coe_le_coe, WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)]

private lemma integers_isOpen : IsOpen (O : Set F) :=
  Valued.isOpen_valuationSubring F

private lemma integers_isCompact : IsCompact (O : Set F) :=
  HeightOneSpectrum.isCompact_adicCompletionIntegers K v

private lemma modulus_of_norm_one [LocallyCompactSpace F] (u : Fˣ) (hu : ‖(u : F)‖ = 1) :
    modulus (u : F) = 1 := by
  let instMeasurableSpace : MeasurableSpace F := borel F
  let instBorelSpace : BorelSpace F := ⟨rfl⟩
  rw [modulus_coe_units]
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := Measure.addHaar)
    (s := (O : Set F)) ((integers_isOpen v).measure_ne_zero _ ⟨0, zero_mem _⟩)
    (integers_isCompact v).measure_lt_top.ne ?_
  have hset : u • (O : Set F) = (O : Set F) := by
    rw [integers_eq_closedBall]
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, Metric.mem_closedBall, Metric.mem_closedBall]
    simp [Units.smul_def, dist_zero_right, norm_mul, hu]
  simp [hset]

private lemma maximalIdeal_image :
    Subtype.val '' (IsLocalRing.maximalIdeal O : Set O) = π • (O : Set F) := by
  ext x
  have hlt : Valued.v x < 1 ↔ Valued.v x ≤ WithZero.exp (-1 : ℤ) := by
    rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
    norm_num
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  have hmem : π⁻¹ • x ∈ (O : Set F) ↔ Valued.v x ≤ WithZero.exp (-1 : ℤ) := by
    rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers]
    change Valued.v ((↑π⁻¹ : F) * x) ≤ 1 ↔ _
    rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, NumberField.AdelicLevel.valued_uniformizerUnit,
      inv_mul_le_iff₀ (pos_iff_ne_zero.mpr WithZero.exp_ne_zero), mul_one]
  rw [hmem, ← hlt]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (Valuation.mem_maximalIdeal_iff _ Valued.v).mp hy
  · intro hx
    refine ⟨⟨x, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hx.le⟩, ?_, rfl⟩
    exact (Valuation.mem_maximalIdeal_iff _ Valued.v).mpr hx

private lemma modulus_uniformizer [LocallyCompactSpace F] :
    modulus (π : F) = (q : ℝ≥0)⁻¹ := by
  let instMeasurableSpace : MeasurableSpace F := borel F
  let instBorelSpace : BorelSpace F := ⟨rfl⟩
  let μ : Measure F := Measure.addHaar
  let i : O →+ F := (v.adicCompletionIntegers K).toSubring.subtype.toAddMonoidHom
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe
    (integers_isOpen v).measurableSet
  let instComapInvariant : (μ.comap i).IsAddLeftInvariant := Measure.IsAddLeftInvariant.comap μ hi
  let M : Ideal O := IsLocalRing.maximalIdeal O
  have hcard : Nat.card (O ⧸ M) = q := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr (v.completionResidueFieldEquiv (K := K)).toEquiv
  have instFiniteResidue : Finite (O ⧸ M) :=
    Finite.of_equiv _ (v.completionResidueFieldEquiv (K := K)).toEquiv.symm
  let p : O →+ (O ⧸ M) := (Ideal.Quotient.mk M).toAddMonoidHom
  have hk : p.ker = M.toAddSubgroup := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  let e : O ⧸ M.toAddSubgroup ≃+ O ⧸ M :=
    hk ▸ QuotientAddGroup.quotientKerEquivOfSurjective p Ideal.Quotient.mk_surjective
  let instFiniteQuotient : Finite (O ⧸ M.toAddSubgroup) := Finite.of_equiv _ e.toEquiv.symm
  let instFiniteIndex : M.toAddSubgroup.FiniteIndex :=
    AddSubgroup.finiteIndex_iff_finite_quotient.mpr inferInstance
  have hindex : M.toAddSubgroup.index = q := by
    rw [AddSubgroup.index_eq_card, Nat.card_congr e.toEquiv, hcard]
  have hm : MeasurableSet (M.toAddSubgroup : Set O) := by
    apply hi.measurableSet_image.mp
    change MeasurableSet (Subtype.val '' (M : Set O))
    rw [maximalIdeal_image]
    exact ((integers_isOpen v).smul₀ (π).ne_zero).measurableSet
  have h := M.toAddSubgroup.index_mul_measure hm (μ.comap i)
  rw [hi.comap_apply, hi.comap_apply, hindex] at h
  change (q : ℝ≥0∞) * μ (Subtype.val '' (M : Set O)) =
    μ (Subtype.val '' Set.univ) at h
  rw [maximalIdeal_image, Set.image_univ, Subtype.range_val] at h
  rw [modulus_coe_units]
  apply distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ)
    ((integers_isOpen v).measure_ne_zero _ ⟨0, zero_mem _⟩)
    (integers_isCompact v).measure_lt_top.ne
  rw [ENNReal.coe_inv (NumberField.HeightOneSpectrum.absNorm_ne_zero v), ENNReal.coe_natCast,
    ← h, ← mul_assoc, ENNReal.inv_mul_cancel, one_mul]
  · exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).pos.ne'
  · exact ENNReal.natCast_ne_top _

private lemma modulus_eq_norm [LocallyCompactSpace F] (x : F) :
    (modulus x : ℝ) = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  let u : Fˣ := Units.mk0 x hx
  change (modulus (u : F) : ℝ) = ‖(u : F)‖
  obtain ⟨w, n, hw, hu⟩ := exists_unit_mul_uniformizer v u
  rw [hu, modulus_coe_units, map_mul, map_zpow, ← modulus_coe_units w, ← modulus_coe_units π,
    modulus_of_norm_one v w hw, modulus_uniformizer v, one_mul, Units.val_mul, norm_mul,
    hw, one_mul, Units.val_zpow_eq_zpow_val, norm_zpow, norm_uniformizer]
  push_cast
  rfl

private lemma isCompact_norm_one : IsCompact {x : F | ‖x‖ = 1} := by
  apply (integers_isCompact v).of_isClosed_subset (isClosed_eq continuous_norm continuous_const)
  rw [integers_eq_closedBall]
  intro x hx
  change ‖x‖ = 1 at hx
  rw [Metric.mem_closedBall, dist_zero_right, hx]

private lemma norm_char_of_norm_one {χ : Fˣ →* ℂˣ} (hχ : Continuous χ) (u : Fˣ)
    (hu : ‖(u : F)‖ = 1) : ‖(χ u : ℂ)‖ = 1 := by
  let S := {x : F | ‖x‖ = 1}
  have hS : S ⊆ {x | x ≠ 0} := by
    intro x hx h0
    change ‖x‖ = 1 at hx
    simp [h0] at hx
  have hc : IsCompact ((fun w : Fˣ => (w : F)) ⁻¹' S) := by
    apply Units.isEmbedding_val₀.isInducing.isCompact_preimage' (isCompact_norm_one v)
    exact fun x hx => ⟨Units.mk0 x (hS hx), rfl⟩
  obtain ⟨M, hM⟩ := (hc.image (Units.continuous_val.comp hχ).norm).bddAbove
  have hle (w : Fˣ) (hw : ‖(w : F)‖ = 1) : ‖(χ w : ℂ)‖ ≤ 1 := by
    by_contra! hgt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hgt
    have hmem : ‖(χ (w ^ n) : ℂ)‖ ∈ (fun w : Fˣ => ‖(χ w : ℂ)‖) ''
        ((fun w : Fˣ => (w : F)) ⁻¹' S) := by
      refine ⟨w ^ n, ?_, rfl⟩
      change ‖((w ^ n : Fˣ) : F)‖ = 1
      simp [hw]
    exact (not_lt_of_ge (hM hmem)) (by simpa [norm_pow] using hn)
  refine le_antisymm (hle u hu) ?_
  have h := hle u⁻¹ (by simp [hu])
  simpa [norm_inv, inv_le_one₀ (norm_pos_iff.mpr (χ u).ne_zero)] using h

private lemma exists_modulus_exponent [LocallyCompactSpace F] {χ : Fˣ →* ℂˣ}
    (hχ : Continuous χ) :
    ∃ σ : ℝ, (∀ u : Fˣ, ‖(χ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ σ) ∧
      ∀ τ : ℝ, (∀ u : Fˣ, ‖(χ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ τ) → τ = σ := by
  let r : ℝ := (q : ℝ)⁻¹
  have hq := residueCard_gt_one v
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r < 1 := (inv_lt_one₀ (zero_lt_one.trans hq)).2 hq
  have hlog : Real.log r ≠ 0 := (Real.log_neg hr hr').ne
  let σ := Real.log ‖(χ π : ℂ)‖ / Real.log r
  have hπ : r ^ σ = ‖(χ π : ℂ)‖ := by
    dsimp only [σ]
    rw [Real.rpow_def_of_pos hr, mul_comm, div_mul_cancel₀ _ hlog,
      Real.exp_log (norm_pos_iff.mpr (χ π).ne_zero)]
  have hσ (u : Fˣ) : ‖(χ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ σ := by
    obtain ⟨w, n, hw, rfl⟩ := exists_unit_mul_uniformizer v u
    rw [modulus_eq_norm, map_mul, Units.val_mul, Units.val_mul, norm_mul, norm_mul,
      norm_char_of_norm_one v hχ w hw, hw, one_mul, one_mul, map_zpow,
      Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, norm_zpow, norm_zpow,
      norm_uniformizer, ← hπ]
    exact Real.rpow_zpow_comm hr.le σ n
  refine ⟨σ, hσ, fun τ hτ => ?_⟩
  have h := (hτ π).symm.trans (hσ π)
  rw [modulus_eq_norm, norm_uniformizer, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr] at h
  exact mul_left_cancel₀ hlog (Real.exp_injective h)

private lemma L_eventually_ne_zero [LocallyCompactSpace F] (χ : Fˣ →* ℂˣ) {σ : ℝ}
    (hσ : ∀ u : Fˣ, ‖(χ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ σ)
    (s : ℂ) : ∀ᶠ z in 𝓝[≠] s, localLFactorAt K v χ z ≠ 0 := by
  let D : ℂ → ℂ := fun z => (localLFactorAt K v χ z)⁻¹
  have hD : AnalyticOnNhd ℂ D Set.univ := fun z _ => (reciprocal_L_entire v χ).analyticAt z
  have hπ : (modulus (π : F) : ℝ) = (q : ℝ)⁻¹ :=
    (modulus_eq_norm v _).trans (norm_uniformizer v)
  have h₀ : D ((1 - σ : ℝ) : ℂ) ≠ 0 := by
    apply inv_ne_zero (L_regular v χ hσ hπ (s := ((1 - σ : ℝ) : ℂ)) _)
    simp
  have h := (hD s (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero
  refine (h.resolve_left fun he => h₀ ?_).mono ?_
  · exact congrFun (hD.eq_of_eventuallyEq analyticOnNhd_const he) _
  · intro z hz
    exact fun hzero => hz (by simp [D, hzero])

private lemma compact_closedBall (r : ℝ) : IsCompact (Metric.closedBall (0 : F) r) := by
  have hq := residueCard_gt_one v
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r hq
  let a : F := ((π : F)⁻¹) ^ n
  have ha : a ≠ 0 := pow_ne_zero _ (inv_ne_zero (π).ne_zero)
  have han : ‖a‖ = (q : ℝ) ^ n := by
    rw [norm_pow, norm_inv, norm_uniformizer, inv_inv]
  apply ((integers_isCompact v).image (continuous_const.mul continuous_id :
    Continuous fun x : F => a * x)).of_isClosed_subset Metric.isClosed_closedBall
  intro x hx
  refine ⟨a⁻¹ * x, ?_, mul_inv_cancel_left₀ ha x⟩
  rw [integers_eq_closedBall, Metric.mem_closedBall, dist_zero_right, norm_mul, norm_inv]
  apply (inv_mul_le_iff₀ (norm_pos_iff.mpr ha)).2
  rw [mul_one, han]
  exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hx : ‖x‖ ≤ r).trans hn.le

private instance instCompletionProperSpace : ProperSpace F where
  isCompact_closedBall x r := by
    simpa only [Metric.vadd_closedBall, vadd_eq_add, add_zero] using (compact_closedBall v r).vadd x

end FinitePlace

section Fourier

open Filter
open scoped NNReal ENNReal Pointwise

private lemma eq_one_of_pow_close {z : ℂ} (hz : ∀ n : ℕ, ‖z ^ n - 1‖ < 1 / 2) : z = 1 := by
  by_contra hne
  have hd : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have step (w : ℂ) (hw : ‖w - 1‖ < 1 / 2) :
      (3 / 2) * ‖w - 1‖ ≤ ‖w ^ 2 - 1‖ := by
    have ht := norm_sub_le (w + 1) (w - 1)
    rw [show w + 1 - (w - 1) = (2 : ℂ) by ring, Complex.norm_ofNat] at ht
    rw [show w ^ 2 - 1 = (w + 1) * (w - 1) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have lower (n : ℕ) : (3 / 2 : ℝ) ^ n * ‖z - 1‖ ≤ ‖z ^ (2 ^ n : ℕ) - 1‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (2 : ℕ), pow_mul, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (step _ (hz _))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1 / 2) / ‖z - 1‖) (show 1 < (3 / 2 : ℝ) by norm_num)
  exact (not_lt_of_ge ((lower n).trans (hz _).le)) ((div_lt_iff₀ hd).mp hn)

private lemma addChar_eventually_one {E : Type*} [AddGroup E] [TopologicalSpace E]
    [NonarchimedeanAddGroup E] (ψ : AddChar E ℂ) (hψ : Continuous ψ) :
    ∀ᶠ x in 𝓝 (0 : E), ψ x = 1 := by
  have hclose : ψ ⁻¹' Metric.ball 1 (1 / 2) ∈ 𝓝 (0 : E) := by
    apply hψ.continuousAt.preimage_mem_nhds
    rw [AddChar.map_zero_eq_one]
    exact Metric.ball_mem_nhds _ (by norm_num)
  obtain ⟨U, hU⟩ := NonarchimedeanAddGroup.is_nonarchimedean _ hclose
  filter_upwards [U.isOpen.mem_nhds U.zero_mem] with x hx
  refine eq_one_of_pow_close fun n => ?_
  have hn := hU (U.toAddSubgroup.nsmul_mem hx n)
  simpa [Metric.mem_ball, dist_eq_norm, AddChar.map_nsmul_eq_pow] using hn

private lemma test_eventually_translation {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {f : E → ℂ} (hf : f ∈ testSpace E) :
    ∀ᶠ a in 𝓝 (0 : E), ∀ x, f (x + a) = f x := by
  have h := (isCompact_support_of_mem hf).eventually_forall_of_forall_eventually
    (P := fun a x => f (x + a) = f x) (x₀ := (0 : E)) fun y _ => by
      have e := (isLocallyConstant_of_mem hf).eventually_eq y
      have h₁ : Filter.Tendsto (fun z : E × E => z.2 + z.1) (𝓝 (0, y)) (𝓝 y) := by
        simpa only [add_zero] using
          ((show Continuous (fun z : E × E => z.2 + z.1) from
            continuous_snd.add continuous_fst).continuousAt (x := (0, y))).tendsto
      have h₂ := continuous_snd.continuousAt (x := ((0 : E), y))
      filter_upwards [h₁.eventually e, h₂.tendsto.eventually e] with z h₁ h₂
      exact h₁.trans h₂.symm
  have hneg : ∀ᶠ a in 𝓝 (0 : E), ∀ x ∈ Function.support f, f (x + -a) = f x := by
    exact (show Filter.Tendsto (fun a : E => -a) (𝓝 0) (𝓝 0) by
      simpa using (continuous_neg.continuousAt (x := (0 : E))).tendsto).eventually h
  filter_upwards [h, hneg] with a ha hna x
  by_cases hx : x ∈ Function.support f
  · exact ha x hx
  by_cases hxa : x + a ∈ Function.support f
  · simpa using (hna (x + a) hxa).symm
  · exact (Function.notMem_support.mp hxa).trans (Function.notMem_support.mp hx).symm

open NumberField

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

local notation "F" => v.adicCompletion K

private lemma tateFourier_mem [MeasurableSpace F] [BorelSpace F] [LocallyCompactSpace F]
    {ψ : AddChar F ℂ} (hψ : Continuous ψ) (hψ₀ : ψ ≠ 1)
    (μ : Measure F) [μ.IsAddHaarMeasure] {f : F → ℂ} (hf : f ∈ testSpace F) :
    tateFourier ψ μ f ∈ testSpace F := by
  refine mem_testSpace_of ?_ ?_
  · obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff_ball.mp (addChar_eventually_one ψ hψ)
    obtain ⟨M, hM⟩ := ((isCompact_support_of_mem hf).image continuous_norm).bddAbove
    let B := max M 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    filter_upwards [Metric.ball_mem_nhds y (div_pos hr hB)] with z hz
    simp only [Metric.mem_ball, dist_eq_norm] at hz
    rw [tateFourier_apply, tateFourier_apply]
    congr 1 with x
    by_cases hx : x ∈ Function.support f
    · have hb : ‖x * (z - y)‖ < r := by
        rw [norm_mul]
        have hxM : ‖x‖ ≤ B := (hM (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
        exact (mul_le_mul_of_nonneg_right hxM (norm_nonneg _)).trans_lt
          (by linear_combination (lt_div_iff₀ hB).mp hz)
      have hker : ψ (x * (z - y)) = 1 :=
        hrball _ (by simpa [Metric.mem_ball, dist_zero_right] using hb)
      rw [show x * z = x * y + x * (z - y) by ring, AddChar.map_add_eq_mul, hker, mul_one]
    · simp [Function.notMem_support.mp hx]
  · have hex : ∃ b, ψ b ≠ 1 := by
      by_contra! h
      apply hψ₀
      ext b
      exact h b
    obtain ⟨b, hb⟩ := hex
    obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff_ball.mp (test_eventually_translation hf)
    refine HasCompactSupport.intro' (compact_closedBall v (‖b‖ / r)) Metric.isClosed_closedBall
      fun y hy => ?_
    have hy' : ‖b‖ / r < ‖y‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy
    have hypos : 0 < ‖y‖ := (div_nonneg (norm_nonneg _) hr.le).trans_lt hy'
    let a := b / y
    have ha : a ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right, norm_div]
      exact (div_lt_iff₀ hypos).mpr (by linear_combination (div_lt_iff₀ hr).mp hy')
    have hab : a * y = b := div_mul_cancel₀ _ (norm_pos_iff.mp hypos)
    have heq := integral_add_right_eq_self (fun x => f x * ψ (x * y)) a (μ := μ)
    simp only [add_mul, AddChar.map_add_eq_mul, hab, ← mul_assoc,
      integral_mul_const, ← tateFourier_apply] at heq
    rw [show (fun x => f (x + a)) = f from funext (hrball a ha)] at heq
    exact (mul_eq_zero.mp (show tateFourier ψ μ f y * (ψ b - 1) = 0 by
      rw [mul_sub, mul_one, heq, sub_self])).resolve_right (sub_ne_zero.mpr hb)

end Fourier

section MultiplicativeMeasure

open NumberField Filter
open scoped NNReal ENNReal Pointwise WithZero

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

local notation "F" => v.adicCompletion K
local notation "q" => Ideal.absNorm v.asIdeal
local notation "π" => NumberField.AdelicLevel.uniformizerUnit (𝓞 K) K v
local notation "O" => v.adicCompletionIntegers K

variable [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]
  [LocallyCompactSpace (v.adicCompletion K)]

private lemma measurable_modulus : Measurable (modulus : F → ℝ≥0) := by
  have h : (modulus : F → ℝ≥0) = fun x => ‖x‖₊ :=
    funext fun x => NNReal.coe_injective (modulus_eq_norm v x)
  rw [h]
  exact continuous_nnNorm.measurable

private lemma map_mul_addHaar (μ : Measure F) [μ.IsAddHaarMeasure] (u : Fˣ) :
    μ.map (fun x => (u : F) * x) = ((modulus (u : F) : ℝ≥0∞))⁻¹ • μ := by
  refine Measure.ext fun S hS => ?_
  have hpre : (fun x => (u : F) * x) ⁻¹' S = u⁻¹ • S := by
    ext x
    rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem, inv_inv, Units.smul_def, smul_eq_mul]
  rw [Measure.map_apply (measurable_const_mul _) hS, hpre, ← distribHaarChar_mul μ, map_inv,
    smul_apply, smul_eq_mul, ← modulus_coe_units,
    ENNReal.coe_inv (modulus_ne_zero u.ne_zero)]

private lemma map_mul_mulMeasure (μ : Measure F) [μ.IsAddHaarMeasure] (u : Fˣ) :
    (mulMeasure μ).map (fun x => (u : F) * x) = mulMeasure μ := by
  let e := MeasurableEquiv.mulLeft₀ (u : F) u.ne_zero
  let C : Set F := {0}ᶜ
  let d : F → ℝ≥0∞ := fun x => (modulus x : ℝ≥0∞)⁻¹
  have hC : MeasurableSet C := (measurableSet_singleton _).compl
  have hd : Measurable d := (measurable_modulus v).coe_nnreal_ennreal.inv
  have hpre : e ⁻¹' C = C := by
    ext x
    simp [C, e, u.ne_zero]
  have hmap : (μ.restrict C).map e = (modulus (u : F) : ℝ≥0∞)⁻¹ • μ.restrict C := by
    rw [← hpre, ← Measure.restrict_map e.measurable hC, hpre,
      MeasurableEquiv.coe_mulLeft₀, map_mul_addHaar v, Measure.restrict_smul]
  refine Measure.ext fun S hS => ?_
  change (((μ.restrict C).withDensity d).map e) S = ((μ.restrict C).withDensity d) S
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
    withDensity_apply _ hS, ← lintegral_indicator (e.measurable hS), ← lintegral_indicator hS]
  have hexpr : (e ⁻¹' S).indicator d =
      fun x => (modulus (u : F) : ℝ≥0∞) * S.indicator d (e x) := by
    funext x
    by_cases hx : e x ∈ S
    · rw [Set.indicator_of_mem (show x ∈ e ⁻¹' S from hx), Set.indicator_of_mem hx]
      change _ = (modulus (u : F) : ℝ≥0∞) * (modulus ((u : F) * x) : ℝ≥0∞)⁻¹
      rw [modulus_mul, ENNReal.coe_mul, ENNReal.mul_inv, ← mul_assoc, ENNReal.mul_inv_cancel]
      · simp [d]
      · exact_mod_cast modulus_ne_zero u.ne_zero
      · exact ENNReal.coe_ne_top
      · exact Or.inr ENNReal.coe_ne_top
      · exact Or.inl ENNReal.coe_ne_top
    · simp [hx, Set.indicator_of_notMem]
  rw [hexpr, lintegral_const_mul _ (show Measurable (fun x => S.indicator d (e x)) from
      (hd.indicator hS).comp e.measurable),
    ← lintegral_map_equiv (S.indicator d) e, hmap, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel, one_mul]
  · exact_mod_cast modulus_ne_zero u.ne_zero
  · exact ENNReal.coe_ne_top

private lemma withDensity_modulus (μ : Measure F) [μ.IsAddHaarMeasure] :
    (mulMeasure μ).withDensity (fun x => (modulus x : ℝ≥0∞)) = μ.restrict {0}ᶜ := by
  have hm : Measurable fun x : F => (modulus x : ℝ≥0∞) :=
    (measurable_modulus v).coe_nnreal_ennreal
  let d : F → ℝ≥0∞ := fun x => (modulus x : ℝ≥0∞)
  have hd : Measurable ((d)⁻¹) := hm.inv
  change (((μ.restrict {0}ᶜ).withDensity d⁻¹).withDensity d) = _
  rw [← withDensity_mul _ hd hm]
  have hne : ∀ᵐ x ∂μ.restrict {0}ᶜ, x ∈ ({0}ᶜ : Set F) :=
    ae_restrict_mem (measurableSet_singleton _).compl
  have heq : (fun x : F => (modulus x : ℝ≥0∞)⁻¹ * (modulus x : ℝ≥0∞)) =ᵐ[μ.restrict {0}ᶜ] 1 := by
    filter_upwards [hne] with x hx
    exact ENNReal.inv_mul_cancel (by exact_mod_cast modulus_ne_zero (by simpa using hx))
      ENNReal.coe_ne_top
  change (μ.restrict {0}ᶜ).withDensity (fun x => (modulus x : ℝ≥0∞)⁻¹ * (modulus x : ℝ≥0∞)) = _
  rw [withDensity_congr_ae heq, withDensity_one]

private def shell (n : ℤ) : Set F := {x | ‖x‖ = ((q : ℝ)⁻¹) ^ n}

omit [MeasurableSpace F] [BorelSpace F] [LocallyCompactSpace F] in
private lemma shell_contains_no_zero (n : ℤ) : shell v n ⊆ ({0}ᶜ : Set F) := by
  have hq := residueCard_gt_one v
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  rintro rfl
  change ‖(0 : F)‖ = ((q : ℝ)⁻¹) ^ n at hx
  exact (zpow_pos (show 0 < ((q : ℝ)⁻¹) by positivity) n).ne' (by simpa using hx.symm)

omit [MeasurableSpace F] [BorelSpace F] [LocallyCompactSpace F] in
private lemma shell_isCompact (n : ℤ) : IsCompact (shell v n) := by
  apply (compact_closedBall v (((q : ℝ)⁻¹) ^ n)).of_isClosed_subset
    (isClosed_eq continuous_norm continuous_const)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hx.le

omit [MeasurableSpace F] [BorelSpace F] [LocallyCompactSpace F] in
private lemma shell_isClopen (n : ℤ) : IsClopen (shell v n) := by
  refine ⟨isClosed_eq continuous_norm continuous_const, ?_⟩
  have hc : shell v n = {x : F | Valued.v x = WithZero.exp (-n)} := by
    ext x
    change ‖x‖ = ((q : ℝ)⁻¹) ^ n ↔ Valued.v x = WithZero.exp (-n)
    have hnorm : (((q : ℝ)⁻¹) ^ n) =
        (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
          (WithZero.exp (-n)) : ℝ) := by
      rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp]
      push_cast
      rw [zpow_neg, inv_zpow]
    rw [FinitePlace.norm_def, hnorm, NNReal.coe_inj]
    exact (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).injective.eq_iff
  rw [hc]
  have h := NumberField.AdelicLevel.valued_uniformizerUnit (𝓞 K) K v
  have h₁ : Valued.v ((π ^ n : Fˣ) : F) = WithZero.exp (-n) := by
    simp only [Units.val_zpow_eq_zpow_val, map_zpow₀, h, ← WithZero.exp_zsmul]
    simp
  rw [← h₁]
  simp_rw [← (Valued.v : Valuation F ℤᵐ⁰).restrict_inj]
  refine Valued.isOpen_sphere F ?_
  rw [ne_eq, ← map_zero (Valued.v : Valuation F ℤᵐ⁰).restrict, Valuation.restrict_inj]
  rw [map_zero]
  exact (Valuation.ne_zero_iff (Valued.v : Valuation F ℤᵐ⁰)).mpr (π ^ n).ne_zero

private lemma mulMeasure_restrict_shell (μ : Measure F) [μ.IsAddHaarMeasure] (n : ℤ) :
    (mulMeasure μ).restrict (shell v n) =
      ((ENNReal.ofReal (((q : ℝ)⁻¹) ^ n))⁻¹) • μ.restrict (shell v n) := by
  have hs := (shell_isClopen v n).isOpen.measurableSet
  rw [mulMeasure, restrict_withDensity hs,
    Measure.restrict_restrict hs, Set.inter_eq_left.mpr (shell_contains_no_zero v n)]
  rw [← withDensity_const]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  have h : (modulus x : ℝ≥0∞) = ENNReal.ofReal (((q : ℝ)⁻¹) ^ n) := by
    rw [← ENNReal.ofReal_coe_nnreal, modulus_eq_norm v x]
    congr 1
  rw [h]

omit [MeasurableSpace F] [BorelSpace F] [LocallyCompactSpace F] in
private lemma shell_cover : (⋃ n : ℤ, shell v n) = ({0}ᶜ : Set F) := by
  refine Set.Subset.antisymm (Set.iUnion_subset (shell_contains_no_zero v)) ?_
  intro x hx
  have hx0 : x ≠ 0 := by simpa using hx
  obtain ⟨u, n, hu, heq⟩ := exists_unit_mul_uniformizer v (Units.mk0 x hx0)
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  change ‖x‖ = _
  rw [show x = ((u * π ^ n : Fˣ) : F) from congrArg Units.val heq, Units.val_mul, norm_mul,
    hu, one_mul, Units.val_zpow_eq_zpow_val, norm_zpow, norm_uniformizer]

omit [MeasurableSpace F] [BorelSpace F] [LocallyCompactSpace F] in
private lemma shell_disjoint : Pairwise (Function.onFun Disjoint (shell v)) := by
  have hq := residueCard_gt_one v
  have hr : (q : ℝ)⁻¹ < 1 := (inv_lt_one₀ (zero_lt_one.trans hq)).mpr hq
  intro i j hij
  refine Set.disjoint_left.mpr fun x hi hj => hij ?_
  exact (zpow_right_strictAnti₀ (by positivity) hr).injective (hi.symm.trans hj)

variable {v} in
private def zetaWeight (χ : Fˣ →* ℂˣ) (s : ℂ) (x : F) : ℂ :=
  MulChar.ofUnitHom χ x * ((modulus x : ℝ) : ℂ) ^ s

omit [MeasurableSpace F] [BorelSpace F] in
private lemma zetaWeight_continuousOn {χ : Fˣ →* ℂˣ} (hχ : Continuous χ) (s : ℂ) :
    ContinuousOn (zetaWeight χ s) ({0}ᶜ : Set F) := by
  apply ContinuousOn.mul
  · rw [continuousOn_iff_continuous_domRestrict]
    let e := unitsHomeomorphNeZero (G₀ := F)
    change Continuous (fun x : {x : F // x ≠ 0} => MulChar.ofUnitHom χ (x : F))
    have h : Continuous (fun x : {x : F // x ≠ 0} => (χ (e.symm x) : ℂ)) :=
      Units.continuous_val.comp (hχ.comp e.symm.continuous)
    convert h using 1
    funext x
    have he : (↑(e.symm x) : F) = x := congrArg Subtype.val (e.apply_symm_apply x)
    exact (congrArg (MulChar.ofUnitHom χ) he.symm).trans (MulChar.ofUnitHom_coe χ _)
  · intro x hx
    simp only [modulus_eq_norm v]
    exact ((Complex.continuousAt_ofReal_cpow_const (‖x‖) s
      (Or.inr (norm_ne_zero_iff.mpr (by simpa using hx)))).comp
        continuous_norm.continuousAt).continuousWithinAt

private lemma zetaWeight_measurable {χ : Fˣ →* ℂˣ} (hχ : Continuous χ) (s : ℂ) :
    Measurable (zetaWeight χ s) :=
  (zetaWeight_continuousOn v hχ s).measurable_of_countable_compl (by simp)

omit [MeasurableSpace F] [BorelSpace F] in
private lemma zetaWeight_mul (χ : Fˣ →* ℂˣ) (s : ℂ) (x y : F) :
    zetaWeight χ s (x * y) = zetaWeight χ s x * zetaWeight χ s y := by
  unfold zetaWeight
  rw [map_mul, modulus_mul, NNReal.coe_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
    (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
  ring

omit [MeasurableSpace F] [BorelSpace F] in
private lemma zetaWeight_on_shell (χ : Fˣ →* ℂˣ) (s : ℂ) {n : ℤ} {x : F} (hx : x ∈ shell v n) :
    zetaWeight χ s x = MulChar.ofUnitHom χ x * ((q : ℂ) ^ (-s)) ^ n := by
  unfold zetaWeight
  rw [modulus_eq_norm v, show ‖x‖ = ((q : ℝ)⁻¹) ^ n from hx, inv_zpow, ← zpow_neg,
    Complex.ofReal_zpow, Complex.ofReal_natCast]
  have harg : (q : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg q)
  rw [← Complex.cpow_int_mul' (by simp [harg, Real.pi_pos]) (by simp [harg, Real.pi_pos.le]),
    Int.cast_neg, neg_mul, ← mul_neg, Complex.cpow_int_mul]

omit [MeasurableSpace F] [BorelSpace F] [LocallyCompactSpace F] in
private lemma shell_map (n : ℤ) :
    (fun x : F => ((π ^ n : Fˣ) : F) * x) ⁻¹' shell v n = shell v 0 := by
  have hq := residueCard_gt_one v
  ext x
  change ‖((π ^ n : Fˣ) : F) * x‖ = ((q : ℝ)⁻¹) ^ n ↔ ‖x‖ = ((q : ℝ)⁻¹) ^ (0 : ℤ)
  rw [norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, norm_uniformizer, zpow_zero]
  have hpos : 0 < ((q : ℝ)⁻¹) ^ n := by positivity
  nth_rw 2 [← mul_one (((q : ℝ)⁻¹) ^ n)]
  exact ⟨mul_left_cancel₀ hpos.ne', congrArg _⟩

private lemma integral_shell_map (μ : Measure F) [μ.IsAddHaarMeasure] (n : ℤ) (g : F → ℂ) :
    (∫ x in shell v n, g x ∂mulMeasure μ) =
      ∫ x in shell v 0, g (((π ^ n : Fˣ) : F) * x) ∂mulMeasure μ := by
  let e := MeasurableEquiv.mulLeft₀ ((π ^ n : Fˣ) : F) (π ^ n).ne_zero
  have h := setIntegral_map_equiv (μ := mulMeasure μ) e g (shell v n)
  rwa [MeasurableEquiv.coe_mulLeft₀, map_mul_mulMeasure v μ, shell_map v n] at h

private lemma shell_measure (μ : Measure F) [μ.IsAddHaarMeasure] (n : ℤ) :
    (mulMeasure μ) (shell v n) = (mulMeasure μ) (shell v 0) := by
  rw [← map_mul_mulMeasure v μ (π ^ n), Measure.map_apply (measurable_const_mul _)
    (shell_isClopen v n).isOpen.measurableSet, shell_map v n, map_mul_mulMeasure v μ]

private lemma shell_mass (μ : Measure F) [μ.IsAddHaarMeasure] :
    0 < (mulMeasure μ) (shell v 0) ∧ (mulMeasure μ) (shell v 0) < ∞ := by
  have h : (mulMeasure μ) (shell v 0) = μ (shell v 0) := by
    rw [← Measure.restrict_apply_univ, mulMeasure_restrict_shell v μ, zpow_zero,
      ENNReal.ofReal_one, inv_one, one_smul, Measure.restrict_apply_univ]
  rw [h]
  exact ⟨(shell_isClopen v 0).isOpen.measure_pos _ ⟨1, by simp [shell]⟩,
    (shell_isCompact v 0).measure_lt_top⟩

private lemma zetaOnShell_integrable (μ : Measure F) [μ.IsAddHaarMeasure]
    {χ : Fˣ →* ℂˣ} (hχ : Continuous χ) {f : F → ℂ} (hf : f ∈ testSpace F)
    (s : ℂ) (n : ℤ) :
    IntegrableOn (fun x => f x * zetaWeight χ s x) (shell v n) (mulMeasure μ) := by
  have hq := residueCard_gt_one v
  have hpos : 0 < ((q : ℝ)⁻¹) ^ n := by positivity
  rw [IntegrableOn, mulMeasure_restrict_shell v μ]
  apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hpos))
  exact (hf.1.continuous.continuousOn.mul ((zetaWeight_continuousOn v hχ s).mono
    (shell_contains_no_zero v n))).integrableOn_compact (shell_isCompact v n)

private def shellCoefficient (μ : Measure F) [μ.IsAddHaarMeasure]
    (χ : Fˣ →* ℂˣ) (f : F → ℂ) (n : ℤ) : ℂ :=
  ∫ x in shell v n, f x * MulChar.ofUnitHom χ x ∂mulMeasure μ

private lemma integral_zetaOnShell (μ : Measure F) [μ.IsAddHaarMeasure]
    (χ : Fˣ →* ℂˣ) (f : F → ℂ) (s : ℂ) (n : ℤ) :
    (∫ x in shell v n, f x * zetaWeight χ s x ∂mulMeasure μ) =
      shellCoefficient v μ χ f n * ((q : ℂ) ^ (-s)) ^ n := by
  rw [shellCoefficient, ← integral_mul_const]
  apply setIntegral_congr_fun (shell_isClopen v n).isOpen.measurableSet
  intro x hx
  simp only [zetaWeight_on_shell v χ s hx, mul_assoc]

private lemma shellCoefficient_of_constant (μ : Measure F) [μ.IsAddHaarMeasure]
    (χ : Fˣ →* ℂˣ) (f : F → ℂ) (n : ℤ) (a : ℂ)
    (hf : ∀ x ∈ shell v n, f x = a) :
    shellCoefficient v μ χ f n =
      (a * (∫ x in shell v 0, MulChar.ofUnitHom χ x ∂mulMeasure μ)) * ((χ π : ℂ) ^ n) := by
  unfold shellCoefficient
  have h := setIntegral_congr_fun (μ := mulMeasure μ)
    (shell_isClopen v n).isOpen.measurableSet
    (f := fun x => f x * MulChar.ofUnitHom χ x)
    (g := fun x => a * MulChar.ofUnitHom χ x) (fun x hx => by simp only [hf x hx])
  rw [h, integral_shell_map v μ n]
  have ht (x : F) : a * MulChar.ofUnitHom χ (((π ^ n : Fˣ) : F) * x) =
      (a * MulChar.ofUnitHom χ x) * (χ π : ℂ) ^ n := by
    rw [map_mul, MulChar.ofUnitHom_coe, map_zpow, Units.val_zpow_eq_zpow_val]
    ring
  simp only [ht, integral_mul_const, integral_const_mul]

private lemma integral_char_shell_zero (μ : Measure F) [μ.IsAddHaarMeasure]
    (χ : Fˣ →* ℂˣ) (hχ : ¬ HasConductorExponentAt K v χ 0) :
    (∫ x in shell v 0, MulChar.ofUnitHom χ x ∂mulMeasure μ) = 0 := by
  rw [hasConductorExponentAt_zero_iff] at hχ
  push Not at hχ
  obtain ⟨w, hw, hwχ⟩ := hχ
  have hwn := (norm_eq_one_iff_valued_eq_one v _).mpr hw
  let e := MeasurableEquiv.mulLeft₀ (w : F) w.ne_zero
  have he : e ⁻¹' shell v 0 = shell v 0 := by
    ext x
    change ‖(w : F) * x‖ = _ ↔ ‖x‖ = _
    rw [norm_mul, hwn, one_mul]
  have h := setIntegral_map_equiv (μ := mulMeasure μ) e (MulChar.ofUnitHom χ) (shell v 0)
  rw [MeasurableEquiv.coe_mulLeft₀, map_mul_mulMeasure v μ] at h
  change _ = ∫ x in e ⁻¹' shell v 0, MulChar.ofUnitHom χ ((w : F) * x) ∂mulMeasure μ at h
  rw [he] at h
  simp only [map_mul, MulChar.ofUnitHom_coe, integral_const_mul] at h
  have hw' : (χ w : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun heq => hwχ (Units.ext heq))
  refine (mul_eq_zero.mp (show ((χ w : ℂ) - 1) *
    (∫ x in shell v 0, MulChar.ofUnitHom χ x ∂mulMeasure μ) = 0 by
    rw [sub_mul, one_mul, ← h, sub_self])).resolve_left hw'

omit [MeasurableSpace F] [BorelSpace F] in
private lemma shell_ratio_norm (χ : Fˣ →* ℂˣ) {σ : ℝ}
    (hσ : ∀ u : Fˣ, ‖(χ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ σ) (s : ℂ) :
    ‖(χ π : ℂ) * (q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-(σ + s.re)) := by
  have hq := zero_lt_one.trans (residueCard_gt_one v)
  rw [norm_mul, hσ, modulus_eq_norm v, norm_uniformizer v, Real.inv_rpow hq.le,
    ← Real.rpow_neg hq.le, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re, ← Real.rpow_add hq]
  ring_nf

omit [MeasurableSpace F] [BorelSpace F] [LocallyCompactSpace F] in
private lemma shell_range_of_test {f : F → ℂ} (hf : f ∈ testSpace F) :
    ∃ m : ℤ, ∃ N : ℕ,
      (∀ n : ℤ, n < m → ∀ x ∈ shell v n, f x = 0) ∧
      ∀ k : ℕ, N ≤ k → ∀ x ∈ shell v (m + k), f x = f 0 := by
  have hq := residueCard_gt_one v
  have hqpos := zero_lt_one.trans hq
  have hr : ((q : ℝ)⁻¹) < 1 := (inv_lt_one₀ hqpos).2 hq
  obtain ⟨M, hM⟩ := ((isCompact_support_of_mem hf).image continuous_norm).bddAbove
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt M hq
  let m : ℤ := -(l : ℤ)
  have hm : ∀ x ∈ Function.support f, ‖x‖ ≤ ((q : ℝ)⁻¹) ^ m := by
    intro x hx
    calc
      ‖x‖ ≤ M := hM (Set.mem_image_of_mem _ hx)
      _ ≤ ((q : ℝ)⁻¹) ^ m := by simpa [m, zpow_neg, zpow_natCast] using hl.le
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hf.1.eventually_eq 0)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (zpow_pos (inv_pos.mpr hqpos) m)) hr
  refine ⟨m, N, fun n hn x hx => ?_, fun k hk x hx => hball x ?_⟩
  · by_contra hx0
    have := hm x hx0
    change ‖x‖ = _ at hx
    rw [hx] at this
    exact (not_le_of_gt (zpow_right_strictAnti₀ (inv_pos.mpr hqpos) hr hn)) this
  · change ‖x‖ = _ at hx
    rw [Metric.mem_ball, dist_zero_right, hx, zpow_add₀ (inv_ne_zero hqpos.ne'), zpow_natCast]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hr.le hk)
      (by positivity)).trans_lt (by
        rw [mul_comm]
        exact (lt_div_iff₀ (zpow_pos (inv_pos.mpr hqpos) m)).mp hN)

omit [MeasurableSpace F] [BorelSpace F] in
private lemma norm_zetaWeight_on_shell (χ : Fˣ →* ℂˣ) {σ : ℝ}
    (hσ : ∀ u : Fˣ, ‖(χ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ σ)
    (s : ℂ) {n : ℤ} {x : F} (hx : x ∈ shell v n) :
    ‖zetaWeight χ s x‖ = ‖(χ π : ℂ) * (q : ℂ) ^ (-s)‖ ^ n := by
  have hx0 : x ≠ 0 := by simpa using shell_contains_no_zero v n hx
  let u : Fˣ := Units.mk0 x hx0
  have hu : ‖MulChar.ofUnitHom χ x‖ = ‖(χ u : ℂ)‖ := by
    exact congrArg norm (MulChar.ofUnitHom_coe χ u)
  have hq := residueCard_gt_one v
  rw [zetaWeight_on_shell v χ s hx, norm_mul, hu, hσ, norm_zpow, norm_mul, mul_zpow,
    hσ, modulus_eq_norm v, modulus_eq_norm v, norm_uniformizer v,
    show ‖(u : F)‖ = _ from hx, Real.rpow_zpow_comm (by positivity)]

private lemma shell_integral_norm_tail (μ : Measure F) [μ.IsAddHaarMeasure]
    (χ : Fˣ →* ℂˣ) {σ : ℝ}
    (hσ : ∀ u : Fˣ, ‖(χ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ σ)
    (f : F → ℂ) (s : ℂ) {n : ℤ} (hf : ∀ x ∈ shell v n, f x = f 0) :
    (∫ x in shell v n, ‖f x * zetaWeight χ s x‖ ∂mulMeasure μ) =
      (mulMeasure μ).real (shell v 0) * ‖f 0‖ * ‖(χ π : ℂ) * (q : ℂ) ^ (-s)‖ ^ n := by
  rw [setIntegral_congr_fun (shell_isClopen v n).isOpen.measurableSet
     (g := fun _ => ‖f 0‖ * ‖(χ π : ℂ) * (q : ℂ) ^ (-s)‖ ^ n)
     (fun x hx => by rw [norm_mul, hf x hx, norm_zetaWeight_on_shell v χ hσ s hx]),
    integral_const, Measure.real, Measure.restrict_apply_univ, shell_measure v μ]
  simp only [smul_eq_mul, Measure.real]
  ring

private lemma zeta_on_shell_union (μ : Measure F) [μ.IsAddHaarMeasure]
    {χ : Fˣ →* ℂˣ} (hχ : Continuous χ) {σ : ℝ}
    (hσ : ∀ u : Fˣ, ‖(χ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ σ)
    {f : F → ℂ} (hf : f ∈ testSpace F) {s : ℂ} (hs : -σ < s.re) {m : ℤ} {N : ℕ}
    (hm : ∀ n : ℤ, n < m → ∀ x ∈ shell v n, f x = 0)
    (hN : ∀ k : ℕ, N ≤ k → ∀ x ∈ shell v (m + k), f x = f 0) :
    Integrable (fun x => f x * zetaWeight χ s x) (mulMeasure μ) ∧
    localZeta μ f χ s =
      (∑ k ∈ Finset.range N, shellCoefficient v μ χ f (m + k) * ((q : ℂ) ^ (-s)) ^ (m + k : ℤ)) +
      (f 0 * (∫ x in shell v 0, MulChar.ofUnitHom χ x ∂mulMeasure μ)) *
        ((χ π : ℂ) * (q : ℂ) ^ (-s)) ^ (m + N : ℤ) *
          (1 - (χ π : ℂ) * (q : ℂ) ^ (-s))⁻¹ := by
  let R : ℂ := (χ π : ℂ) * (q : ℂ) ^ (-s)
  have hR : ‖R‖ < 1 := by
    rw [show ‖R‖ = _ from shell_ratio_norm v χ hσ s]
    exact Real.rpow_lt_one_of_one_lt_of_neg (residueCard_gt_one v) (by linarith)
  have hR0 : R ≠ 0 := mul_ne_zero (χ π).ne_zero
    (fun h => (residueCard_ne_zero v) ((Complex.cpow_eq_zero_iff _ _).mp h).1)
  let S := fun k : ℕ => shell v (m + k)
  let g := fun x => f x * zetaWeight χ s x
  have hS (k : ℕ) : MeasurableSet (S k) := (shell_isClopen v _).isOpen.measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    exact shell_disjoint v (show m + (i : ℤ) ≠ m + (j : ℤ) by omega)
  have htail (i : ℕ) :
      (∫ x in S (i + N), ‖g x‖ ∂mulMeasure μ) =
        ((mulMeasure μ).real (shell v 0) * ‖f 0‖ * ‖R‖ ^ (m + N : ℤ)) * ‖R‖ ^ i := by
    rw [shell_integral_norm_tail v μ χ hσ f s (hN _ (by omega))]
    change _ * ‖R‖ ^ (m + ((i + N : ℕ) : ℤ)) = _
    rw [show m + ((i + N : ℕ) : ℤ) = (m + N) + i by push_cast; ring,
      zpow_add₀ (norm_ne_zero_iff.mpr hR0), zpow_natCast]; ring
  have hsumNorm : Summable (fun k => ∫ x in S k, ‖g x‖ ∂mulMeasure μ) := by
    apply (summable_nat_add_iff N).mp
    simpa only [htail] using (summable_geometric_of_lt_one (norm_nonneg R) hR).mul_left
      ((mulMeasure μ).real (shell v 0) * ‖f 0‖ * ‖R‖ ^ (m + N : ℤ))
  have hI : IntegrableOn g (⋃ k, S k) (mulMeasure μ) :=
    integrableOn_iUnion_of_summable_integral_norm
      (fun k => zetaOnShell_integrable v μ hχ hf s (m + k)) hsumNorm
  have hzero : ∀ x ∉ ⋃ k, S k, g x = 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · simp only [hx0, g, zetaWeight, MulChar.map_zero, zero_mul, mul_zero]
    have hx' : x ∈ ⋃ n : ℤ, shell v n := by
      rw [shell_cover v]
      simpa using hx0
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx'
    have hnm : n < m := by
      by_contra! h
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = n - m := CanLift.prf _ (sub_nonneg.mpr h)
      apply hx
      have hnk : n = m + k := by omega
      exact Set.mem_iUnion.mpr ⟨k, by simpa only [S, ← hnk] using hn⟩
    simp [g, hm n hnm x hn]
  have heq : (⋃ k, S k).indicator g = g := by
    funext x
    by_cases hx : x ∈ ⋃ k, S k <;> simp [hx, hzero]
  have hi : Integrable g (mulMeasure μ) := by
    rw [← heq]
    exact hI.integrable_indicator (MeasurableSet.iUnion hS)
  refine ⟨hi, ?_⟩
  simp only [localZeta, mul_assoc]
  change (∫ x, g x ∂mulMeasure μ) = _
  conv_lhs => rw [← heq]
  rw [integral_indicator (MeasurableSet.iUnion hS)]
  have hassum := hasSum_integral_iUnion hS hdisj hI
  rw [hassum.tsum_eq.symm, ← hassum.summable.sum_add_tsum_nat_add N]
  simp only [S, g, integral_zetaOnShell]
  congr 1
  have hterm (i : ℕ) :
      shellCoefficient v μ χ f (m + (i + N : ℕ)) *
          ((q : ℂ) ^ (-s)) ^ (m + (i + N : ℕ) : ℤ) =
        (f 0 * (∫ x in shell v 0, MulChar.ofUnitHom χ x ∂mulMeasure μ)) *
          R ^ (m + N : ℤ) * R ^ i := by
    rw [shellCoefficient_of_constant v μ χ f _ (f 0) (hN _ (by omega)), mul_assoc, ← mul_zpow,
      show m + ((i + N : ℕ) : ℤ) = (m + N) + i by push_cast; ring]
    change _ * R ^ _ = _
    rw [zpow_add₀ hR0, zpow_natCast]
    simp only [mul_assoc]
  simp only [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hR, R, mul_assoc]

end MultiplicativeMeasure

section Laurent

open Filter
open scoped Polynomial

private abbrev laurentAlgebra (q : ℕ) : Subalgebra ℂ (ℂ → ℂ) :=
  Algebra.adjoin ℂ {fun s : ℂ => (q : ℂ) ^ s, fun s : ℂ => (q : ℂ) ^ (-s)}

private def laurentPower (q : ℕ) (n : ℤ) (s : ℂ) : ℂ := ((q : ℂ) ^ (-s)) ^ n

private lemma laurentPower_mem (q : ℕ) (n : ℤ) : laurentPower q n ∈ tateLaurentSpace q := by
  have hp : (fun s : ℂ => (q : ℂ) ^ s) ∈ laurentAlgebra q := Algebra.subset_adjoin (by simp)
  have hn : (fun s : ℂ => (q : ℂ) ^ (-s)) ∈ laurentAlgebra q := Algebra.subset_adjoin (by simp)
  cases n with
  | ofNat n =>
    exact (show (fun s : ℂ => (q : ℂ) ^ (-s)) ^ n ∈ laurentAlgebra q from pow_mem hn _)
  | negSucc n =>
    have h : laurentPower q (Int.negSucc n) = (fun s : ℂ => (q : ℂ) ^ s) ^ (n + 1) := by
      funext s
      simp only [laurentPower, Int.negSucc_eq, ← Int.natCast_succ, zpow_neg, zpow_natCast,
        Complex.cpow_neg, inv_pow, inv_inv, Pi.pow_apply]
    rw [h]
    exact pow_mem hp _

private lemma laurent_differentiable {q : ℕ} (hq : q ≠ 0)
    {f : ℂ → ℂ} (hf : f ∈ tateLaurentSpace q) : Differentiable ℂ f := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  apply Algebra.adjoin_induction (p := fun f _ => Differentiable ℂ f) _ _ _ _ hf
  · intro g hg
    rcases (show g = _ ∨ g = _ from Set.mem_insert_iff.mp hg |>.imp_right Set.mem_singleton_iff.mp)
      with rfl | rfl
    · exact differentiable_id.const_cpow (Or.inl hq')
    · exact differentiable_id.neg.const_cpow (Or.inl hq')
  · exact fun c => differentiable_const c
  · exact fun f g _ _ hf hg => hf.add hg
  · exact fun f g _ _ hf hg => hf.mul hg

private lemma laurent_eq_span (q : ℕ) (hq : q ≠ 0) :
    tateLaurentSpace q = Submodule.span ℂ (Set.range (laurentPower q)) := by
  let S := Submodule.span ℂ (Set.range (laurentPower q))
  have hp (n : ℤ) : laurentPower q n ∈ S := Submodule.subset_span ⟨n, rfl⟩
  have hm (f g : ℂ → ℂ) (hf : f ∈ S) (hg : g ∈ S) : f * g ∈ S := by
    induction hf using Submodule.span_induction with
    | zero => simp
    | add f₁ f₂ _ _ h₁ h₂ => simpa [add_mul] using S.add_mem h₁ h₂
    | smul c f _ h => simpa [smul_mul_assoc] using S.smul_mem c h
    | mem f hf =>
      obtain ⟨i, rfl⟩ := hf
      induction hg using Submodule.span_induction with
      | zero => simp
      | add g₁ g₂ _ _ h₁ h₂ => simpa [mul_add] using S.add_mem h₁ h₂
      | smul c g _ h => simpa [mul_smul_comm] using S.smul_mem c h
      | mem g hg =>
        obtain ⟨j, rfl⟩ := hg
        have heq : laurentPower q i * laurentPower q j = laurentPower q (i + j) := by
          funext s
          simp only [Pi.mul_apply, laurentPower]
          rw [zpow_add₀]
          exact fun h => hq (Nat.cast_eq_zero.mp ((Complex.cpow_eq_zero_iff _ _).mp h).1)
        exact heq ▸ hp (i + j)
  apply le_antisymm
  · intro f hf
    refine Algebra.adjoin_induction (p := fun f _ => f ∈ S) ?_ ?_
      (fun _ _ _ _ => S.add_mem) (fun _ _ _ _ => hm _ _) hf
    · intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hh
      · have heq : (fun s : ℂ => (q : ℂ) ^ s) = laurentPower q (-1) := by
          ext s
          simp [laurentPower, Complex.cpow_neg]
        exact heq ▸ hp (-1)
      · rw [Set.mem_singleton_iff.mp hh]
        have heq : (fun s : ℂ => (q : ℂ) ^ (-s)) = laurentPower q 1 := by
          ext s
          simp [laurentPower]
        exact heq ▸ hp 1
    · intro c
      have heq : algebraMap ℂ (ℂ → ℂ) c = c • laurentPower q 0 := by
        ext s
        simp [laurentPower]
      rw [heq]
      exact S.smul_mem c (hp 0)
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (laurentPower_mem q))

end Laurent

section Continuation

open NumberField Filter
open scoped NNReal ENNReal Pointwise

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

local notation "F" => v.adicCompletion K
local notation "q" => Ideal.absNorm v.asIdeal
local notation "π" => NumberField.AdelicLevel.uniformizerUnit (𝓞 K) K v
local notation "L" => localLFactorAt K v

variable [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]
  [LocallyCompactSpace (v.adicCompletion K)]
variable (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure]

omit [MeasurableSpace F] [BorelSpace F] [LocallyCompactSpace F] in
private lemma reciprocal_L_mem (χ : Fˣ →* ℂˣ) : (fun s => (L χ s)⁻¹) ∈ tateLaurentSpace q := by
  change (fun s => (L χ s)⁻¹) ∈ laurentAlgebra q
  by_cases hχ : HasConductorExponentAt K v χ 0
  · have heq : (fun s => (L χ s)⁻¹) = 1 - (χ π : ℂ) • laurentPower q 1 := by
      funext s
      simp [localLFactorAt_of_hasConductorExponentAt_zero K v hχ, laurentPower]
    rw [heq]
    exact (laurentAlgebra q).sub_mem (one_mem _)
      ((laurentAlgebra q).toSubmodule.smul_mem _ (laurentPower_mem q 1))
  · have heq : (fun s => (L χ s)⁻¹) = 1 := by
      funext s
      simp [localLFactorAt_of_not_hasConductorExponentAt_zero K v hχ]
    rw [heq]
    exact one_mem _

private lemma exists_normalized {χ : Fˣ →* ℂˣ} (hχ : Continuous χ)
    {σ : ℝ} (hσ : ∀ u : Fˣ, ‖(χ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ σ)
    {f : F → ℂ} (hf : f ∈ testSpace F) :
    ∃ G ∈ tateLaurentSpace q, ∀ s : ℂ, -σ < s.re →
      Integrable (fun x => f x * zetaWeight χ s x) (mulMeasure μ) ∧
      G s = localZeta μ f χ s / L χ s := by
  obtain ⟨m, N, hm, hN⟩ := shell_range_of_test v hf
  let P : ℂ → ℂ := ∑ k ∈ Finset.range N, shellCoefficient v μ χ f (m + k) • laurentPower q (m + k)
  let C : ℂ := f 0 * (∫ x in shell v 0, MulChar.ofUnitHom χ x ∂mulMeasure μ)
  let T := (C * (χ π : ℂ) ^ (m + N : ℤ)) • laurentPower q (m + N)
  let D : ℂ → ℂ := fun s => (L χ s)⁻¹
  have hP : P ∈ tateLaurentSpace q :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (laurentPower_mem q (m + k))
  have hT : T ∈ tateLaurentSpace q := Submodule.smul_mem _ _ (laurentPower_mem q (m + N))
  refine ⟨D * P + T, (laurentAlgebra q).add_mem
    ((laurentAlgebra q).mul_mem (reciprocal_L_mem v χ) hP) hT, fun s hs => ?_⟩
  obtain ⟨hi, hZ⟩ := zeta_on_shell_union v μ hχ hσ hf hs hm hN
  refine ⟨hi, ?_⟩
  have hP' : P s =
      ∑ k ∈ Finset.range N, shellCoefficient v μ χ f (m + k) * ((q : ℂ) ^ (-s)) ^ (m + k : ℤ) := by
    simp [P, laurentPower, Finset.sum_apply, smul_eq_mul]
  have hT' : T s = C * ((χ π : ℂ) * (q : ℂ) ^ (-s)) ^ (m + N : ℤ) := by
    simp [T, laurentPower, smul_eq_mul, mul_zpow, mul_assoc]
  change D s * P s + T s = localZeta μ f χ s / L χ s
  rw [hZ, ← hP', ← hT']
  by_cases hχ₀ : HasConductorExponentAt K v χ 0
  · have hL := L_regular v χ hσ ((modulus_eq_norm v _).trans (norm_uniformizer v)) hs
    rw [localLFactorAt_of_hasConductorExponentAt_zero K v hχ₀] at hL
    have hD : D s = (1 - (χ π : ℂ) * (q : ℂ) ^ (-s)) := by
      simp [D, localLFactorAt_of_hasConductorExponentAt_zero K v hχ₀]
    rw [hD, localLFactorAt_of_hasConductorExponentAt_zero K v hχ₀]
    field_simp [show 1 - (χ π : ℂ) * (q : ℂ) ^ (-s) ≠ 0 from fun h => hL (by simp [h])]
  · simp only [hT', C, integral_char_shell_zero v μ χ hχ₀, mul_zero, zero_mul, add_zero, D,
      localLFactorAt_of_not_hasConductorExponentAt_zero K v hχ₀, inv_one, one_mul, div_one]

private lemma eq_of_eqOn_halfPlane {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) {r : ℝ} (h : ∀ s : ℂ, r < s.re → f s = g s) : f = g := by
  apply AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) (z₀ := (r + 1 : ℝ))
  have hs : IsOpen {s : ℂ | r < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hm : {s : ℂ | r < s.re} ∈ 𝓝 ((r + 1 : ℝ) : ℂ) := hs.mem_nhds (by simp)
  exact Filter.Eventually.mono hm fun s hs => h s hs

private lemma localZeta_smul (χ : Fˣ →* ℂˣ) (s : ℂ) (a : ℂ) (f : F → ℂ) :
    localZeta μ (a • f) χ s = a * localZeta μ f χ s := by
  simp only [localZeta, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

omit [MeasurableSpace F] [BorelSpace F] [LocallyCompactSpace F] in
private lemma test_dilate {f : F → ℂ} (hf : f ∈ testSpace F) (u : Fˣ) :
    (fun x => f ((u : F) * x)) ∈ testSpace F :=
  ⟨hf.1.comp_continuous (continuous_const.mul continuous_id),
    hf.2.comp_homeomorph (Homeomorph.mulLeft₀ (u : F) u.ne_zero)⟩

private lemma localZeta_dilate (χ : Fˣ →* ℂˣ) (s : ℂ) (f : F → ℂ) (u : Fˣ) :
    localZeta μ (fun x => f ((↑u⁻¹ : F) * x)) χ s = zetaWeight χ s u * localZeta μ f χ s := by
  let e := MeasurableEquiv.mulLeft₀ (u : F) u.ne_zero
  have h := (e.measurableEmbedding.integral_map
    (fun x => f ((↑u⁻¹ : F) * x) * zetaWeight χ s x) (μ := mulMeasure μ))
  rw [MeasurableEquiv.coe_mulLeft₀, map_mul_mulMeasure v μ] at h
  simp only [localZeta, mul_assoc]
  change (∫ x, f ((↑u⁻¹ : F) * x) * zetaWeight χ s x ∂mulMeasure μ) = _
  rw [h]
  simp only [Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ u.ne_zero, zetaWeight_mul]
  calc
    _ = ∫ x, zetaWeight χ s u * (f x * zetaWeight χ s x) ∂mulMeasure μ := by
      congr 1 with x
      ring
    _ = _ := integral_const_mul _ _

private lemma integral_char_unramified (χ : Fˣ →* ℂˣ) (hχ : HasConductorExponentAt K v χ 0) :
    (∫ x in shell v 0, MulChar.ofUnitHom χ x ∂mulMeasure μ) =
      ((mulMeasure μ).real (shell v 0) : ℂ) := by
  have heq : ∀ x ∈ shell v 0, MulChar.ofUnitHom χ x = 1 := by
    intro x hx
    have hx₀ : x ≠ 0 := by simpa using shell_contains_no_zero v 0 hx
    let u : Fˣ := Units.mk0 x hx₀
    rw [show x = (u : F) from rfl, MulChar.ofUnitHom_coe,
      (hasConductorExponentAt_zero_iff K v).mp hχ u]
    · rfl
    apply (norm_eq_one_iff_valued_eq_one v _).mp
    have h : ‖x‖ = ((q : ℝ)⁻¹) ^ (0 : ℤ) := hx
    change ‖x‖ = 1
    simpa using h
  rw [setIntegral_congr_fun (shell_isClopen v 0).isOpen.measurableSet (g := fun _ => 1) heq,
    integral_const, Measure.real, Measure.restrict_apply_univ]
  simp [Complex.real_smul, Measure.real]

private lemma exists_ramified_test {χ : Fˣ →* ℂˣ} (hχ : Continuous χ) :
    ∃ f ∈ testSpace F, ∀ s, localZeta μ f χ s = 1 := by
  classical
  let C := shell v 0
  have hC : IsClopen C := shell_isClopen v 0
  let g : F → ℂ := MulChar.ofUnitHom χ
  have hg : ContinuousOn g C := by
    have h := (zetaWeight_continuousOn v hχ 0).mono (shell_contains_no_zero v 0)
    have hfun : zetaWeight χ 0 = g := by funext x; simp [zetaWeight, g]
    simpa only [hfun] using h
  have h₁ : (1 : F) ∈ C := by simp [C, shell]
  have h₁C : C ∈ 𝓝 (1 : F) := hC.isOpen.mem_nhds h₁
  have hg₁ : ContinuousAt g 1 := hg.continuousAt h₁C
  have h₁g : g 1 = 1 := map_one _
  have hClose : ∀ᶠ x in 𝓝 (1 : F), x ∈ C ∧ 1 / 2 < (g x).re := by
    refine Filter.Eventually.and h₁C ?_
    have h := (Complex.continuous_re.continuousAt.comp hg₁).tendsto
    exact h.eventually (Ioi_mem_nhds (by change 1 / 2 < (g 1).re; rw [h₁g]; norm_num))
  have hNear : {a : F | 1 + a ∈ C ∧ 1 / 2 < (g (1 + a)).re} ∈ 𝓝 (0 : F) := by
    have ht : Tendsto (fun a : F => 1 + a) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : F))).add (tendsto_id (x := 𝓝 (0 : F)))
    exact ht.eventually hClose
  obtain ⟨U, hU⟩ := NonarchimedeanAddGroup.is_nonarchimedean _ hNear
  let S := (Homeomorph.addLeft (1 : F)) '' (U : Set F)
  have hS : IsClopen S := ⟨(Homeomorph.addLeft (1 : F)).isClosedMap _ U.isClosed,
    (Homeomorph.addLeft (1 : F)).isOpenMap _ U.isOpen⟩
  have hSc : S ⊆ C := by rintro _ ⟨a, ha, rfl⟩; exact (hU ha).1
  have hSr : ∀ x ∈ S, 1 / 2 ≤ (g x).re := by rintro _ ⟨a, ha, rfl⟩; exact (hU ha).2.le
  have hSk := (shell_isCompact v 0).of_isClosed_subset hS.isClosed hSc
  have hmeasure : (mulMeasure μ).restrict S = μ.restrict S := by
    rw [← Measure.restrict_restrict_of_subset hSc, mulMeasure_restrict_shell v μ,
      zpow_zero, ENNReal.ofReal_one, inv_one, one_smul, Measure.restrict_restrict_of_subset hSc]
  let I := ∫ x in S, g x ∂mulMeasure μ
  have hI : I ≠ 0 := by
    have hSm : S.Nonempty := ⟨1, 0, U.zero_mem, add_zero _⟩
    have hmass : 0 < μ.real S := ENNReal.toReal_pos
      (hS.isOpen.measure_ne_zero _ hSm) hSk.measure_lt_top.ne
    have hgi : IntegrableOn g S μ := (hg.mono hSc).integrableOn_compact hSk
    have hm := setIntegral_mono_on
      ((continuousOn_const : ContinuousOn (fun _ : F => (1 / 2 : ℝ)) S).integrableOn_compact hSk)
      hgi.re hS.isOpen.measurableSet hSr
    have hIr : 0 < I.re := by
      change 0 < (∫ x, g x ∂(mulMeasure μ).restrict S).re
      rw [hmeasure]
      change 0 < RCLike.re (∫ x in S, g x ∂μ)
      rw [← integral_re hgi]
      apply lt_of_lt_of_le _ hm
      rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
      exact mul_pos hmass (by norm_num)
    exact fun h => by simp [h] at hIr
  let f := S.indicator (fun _ => (1 : ℂ))
  have hf : f ∈ testSpace F := indicator_mem_testSpace hS hSk 1
  have hZ (s : ℂ) : localZeta μ f χ s = I := by
    simp only [localZeta, mul_assoc]
    change (∫ x, f x * zetaWeight χ s x ∂mulMeasure μ) = _
    have h : (fun x => f x * zetaWeight χ s x) = S.indicator g := by
      funext x
      by_cases hx : x ∈ S
      · simp [f, Set.indicator_of_mem hx, zetaWeight_on_shell v χ s (hSc hx), g]
      · simp [f, hx]
    rw [h, integral_indicator hS.isOpen.measurableSet]
  refine ⟨I⁻¹ • f, (testSpace F).smul_mem _ hf, fun s => ?_⟩
  rw [localZeta_smul v μ, hZ, inv_mul_cancel₀ hI]

private lemma exists_L_test {χ : Fˣ →* ℂˣ} (hχ : Continuous χ) {σ : ℝ}
    (hσ : ∀ u : Fˣ, ‖(χ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ σ) :
    ∃ f ∈ testSpace F, ∀ s : ℂ, -σ < s.re → localZeta μ f χ s = L χ s := by
  classical
  by_cases hχ₀ : HasConductorExponentAt K v χ 0
  · let O : Set F := v.adicCompletionIntegers K
    let f := O.indicator (fun _ => (1 : ℂ))
    have hf : f ∈ testSpace F := indicator_mem_testSpace
      ⟨(integers_isCompact v).isClosed, integers_isOpen v⟩ (integers_isCompact v) 1
    let a : ℂ := (mulMeasure μ).real (shell v 0)
    have hmass := shell_mass v μ
    have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hmass.1.ne' hmass.2.ne).ne'
    refine ⟨a⁻¹ • f, (testSpace F).smul_mem _ hf, fun s hs => ?_⟩
    have hq := residueCard_gt_one v
    have hrpos : 0 < (q : ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans hq)
    have hr : (q : ℝ)⁻¹ < 1 := (inv_lt_one₀ (zero_lt_one.trans hq)).mpr hq
    have hm (n : ℤ) (hn : n < 0) (x : F) (hx : x ∈ shell v n) : f x = 0 := by
      have hn' := (zpow_right_strictAnti₀ hrpos hr) hn
      change ((q : ℝ)⁻¹) ^ (0 : ℤ) < ((q : ℝ)⁻¹) ^ n at hn'
      rw [zpow_zero] at hn'
      apply Set.indicator_of_notMem
      simpa [O, integers_eq_closedBall v, Metric.mem_closedBall, dist_zero_right,
        show ‖x‖ = _ from hx] using hn'
    have hN (k : ℕ) (_ : 0 ≤ k) (x : F) (hx : x ∈ shell v ((0 : ℤ) + k)) : f x = f 0 := by
      dsimp only [f]
      rw [Set.indicator_of_mem (show (0 : F) ∈ O from zero_mem _)]
      apply Set.indicator_of_mem
      rw [show O = Metric.closedBall 0 1 from integers_eq_closedBall v,
        Metric.mem_closedBall, dist_zero_right, show ‖x‖ = _ from hx, zero_add, zpow_natCast]
      exact pow_le_one₀ hrpos.le hr.le
    have hZ := (zeta_on_shell_union v μ hχ hσ hf hs (m := 0) (N := 0) hm hN).2
    rw [localZeta_smul v μ, hZ, integral_char_unramified v μ χ hχ₀,
      localLFactorAt_of_hasConductorExponentAt_zero K v hχ₀]
    simp [f, O, a, ha]
  · obtain ⟨f, hf, hZ⟩ := exists_ramified_test v μ hχ
    exact ⟨f, hf, fun s _ => (hZ s).trans
      (localLFactorAt_of_not_hasConductorExponentAt_zero K v hχ₀ s).symm⟩

private lemma scaled_integral_eq (χ : Fˣ →* ℂˣ) (t : ℝ) (ht : 0 < t) (f : F → ℂ) (s : ℂ) :
    (t : ℂ) * localZeta μ f χ s =
      ∫ x, f x * zetaWeight χ s x ∂(ENNReal.ofReal t • mulMeasure μ) := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal ht.le]
  simp only [localZeta, zetaWeight, mul_assoc, Complex.real_smul]

omit [MeasurableSpace F] [BorelSpace F] in
private lemma zetaWeight_uniformizer_pow (χ : Fˣ →* ℂˣ) (s : ℂ) (n : ℤ) :
    zetaWeight χ s ((π ^ n : Fˣ) : F) =
      (χ π : ℂ) ^ n * laurentPower q n s := by
  have hx : (((π ^ n : Fˣ) : F)) ∈ shell v n := by
    change ‖((π ^ n : Fˣ) : F)‖ = _
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_uniformizer]
  rw [zetaWeight_on_shell v χ s hx, MulChar.ofUnitHom_coe, map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

private lemma exists_scaled_continuation {χ : Fˣ →* ℂˣ} (hχ : Continuous χ) {σ : ℝ}
    (hσ : ∀ u : Fˣ, ‖(χ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ σ) :
    ∃ A : ℝ → (F → ℂ) → ℂ → ℂ,
      (∀ (t : ℝ), 0 < t → IsTateZetaContinuation K v μ χ σ t (A t)) ∧
      ∀ t f s, A t f s = (t : ℂ) * A 1 f s := by
  classical
  have ex (f : F → ℂ) : ∃ G ∈ tateLaurentSpace q, f ∈ testSpace F → ∀ s : ℂ, -σ < s.re →
      Integrable (fun x => f x * zetaWeight χ s x) (mulMeasure μ) ∧
      G s = localZeta μ f χ s / L χ s := by
    by_cases hf : f ∈ testSpace F
    · obtain ⟨G, hG, hi⟩ := exists_normalized v μ hχ hσ hf
      exact ⟨G, hG, fun _ => hi⟩
    · exact ⟨0, zero_mem _, fun h => (hf h).elim⟩
  choose G hG hAG using ex
  have hq : q ≠ 0 := (NumberField.HeightOneSpectrum.one_lt_absNorm v).pos.ne'
  have hdiff (f : F → ℂ) : Differentiable ℂ (G f) := laurent_differentiable hq (hG f)
  have hreg (s : ℂ) (hs : -σ < s.re) : L χ s ≠ 0 :=
    L_regular v χ hσ ((modulus_eq_norm v _).trans (norm_uniformizer v)) hs
  let A : ℝ → (F → ℂ) → ℂ → ℂ := fun t f => (t : ℂ) • G f
  refine ⟨A, ?_, fun _ _ _ => by simp [A]⟩
  have hA_diff (t : ℝ) (f : F → ℂ) : Differentiable ℂ (A t f) :=
    (differentiable_const _).mul (hdiff f)
  have hA_agree (t : ℝ) (f : F → ℂ) (hf : f ∈ testSpace F) (s : ℂ) (hs : -σ < s.re) :
      A t f s = (t : ℂ) * localZeta μ f χ s / L χ s := by
    change (t : ℂ) * G f s = _
    rw [(hAG f hf s hs).2, mul_div_assoc]
  have hL_mer : Meromorphic (L χ) := by
    intro s
    have h := ((reciprocal_L_entire v χ).analyticAt s).meromorphicAt.inv
    change MeromorphicAt ((L χ)⁻¹)⁻¹ s at h
    rwa [inv_inv] at h
  intro t ht
  have ht₀ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  obtain ⟨f₀, hf₀, hZ⟩ := exists_L_test v μ hχ hσ
  refine ⟨?_, ?_, fun f _ => hA_diff t f, hA_agree t, ?_, hreg,
    fun f _ => (fun s => (hA_diff t f).analyticAt s |>.meromorphicAt.mul (hL_mer s)), ?_, ?_⟩
  · intro f hf s hs
    have hi := (hAG f hf s hs).1.smul_measure (ENNReal.ofReal_ne_top : ENNReal.ofReal t ≠ ∞)
    convert hi using 1
    simp only [zetaWeight, mul_assoc]
  · intro f hf
    apply DifferentiableOn.congr (f := fun s => A t f s * L χ s)
    · refine (hA_diff t f).differentiableOn.mul ?_
      intro s hs
      have d := (reciprocal_L_entire v χ).differentiableAt.inv (inv_ne_zero (hreg s hs))
      change DifferentiableAt ℂ ((L χ)⁻¹)⁻¹ s at d
      rw [inv_inv] at d
      exact d.differentiableWithinAt
    · intro s hs
      rw [hA_agree t f hf s hs, div_mul_cancel₀ _ (hreg s hs)]
  · intro f _ s _
    simpa only [zetaWeight, mul_assoc] using scaled_integral_eq v μ χ t ht f s
  · rw [laurent_eq_span q hq]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨f, -, rfl⟩
      rw [← laurent_eq_span q hq]
      exact Submodule.smul_mem _ _ (hG f)
    · apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      let u : Fˣ := π ^ n
      let b : ℂ := ((t : ℂ) * (χ π : ℂ) ^ n)⁻¹
      let f := b • (fun x => f₀ ((↑u⁻¹ : F) * x))
      have hf : f ∈ testSpace F := (testSpace F).smul_mem _ (test_dilate v hf₀ u⁻¹)
      apply Submodule.subset_span
      refine ⟨f, hf, eq_of_eqOn_halfPlane (r := -σ) (hA_diff t f)
        (laurent_differentiable hq (laurentPower_mem q n)) fun s hs => ?_⟩
      rw [hA_agree t f hf s hs, localZeta_smul v μ, localZeta_dilate v μ, hZ s hs]
      change (t : ℂ) * (b * (zetaWeight χ s ((π ^ n : Fˣ) : F) * L χ s)) / L χ s = _
      rw [zetaWeight_uniformizer_pow v χ s n, ← mul_assoc, ← mul_assoc,
        mul_div_cancel_right₀ _ (hreg s hs)]
      have hn : (χ π : ℂ) ^ n ≠ 0 := zpow_ne_zero _ (χ π).ne_zero
      dsimp [b]
      field_simp
  · let f := (t : ℂ)⁻¹ • f₀
    have hf : f ∈ testSpace F := (testSpace F).smul_mem _ hf₀
    refine ⟨f, hf, eq_of_eqOn_halfPlane (r := -σ) (hA_diff t f)
      (differentiable_const _) fun s hs => ?_⟩
    rw [hA_agree t f hf s hs, localZeta_smul v μ, hZ s hs, ← mul_assoc,
      mul_inv_cancel₀ ht₀, one_mul, div_self (hreg s hs)]
    rfl

end Continuation

section LaurentMonomial

open Polynomial
open scoped Polynomial

private lemma laurent_reflect {q : ℕ} (hq : q ≠ 0) {f : ℂ → ℂ}
    (hf : f ∈ tateLaurentSpace q) : (fun s => f (1 - s)) ∈ tateLaurentSpace q := by
  have hqℂ : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  rw [laurent_eq_span q hq] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨n, rfl⟩ := hg
    have h : (fun s => laurentPower q n (1 - s)) =
        ((q : ℂ)⁻¹ ^ n) • laurentPower q (-n) := by
      funext s
      simp only [laurentPower, Pi.smul_apply, smul_eq_mul]
      rw [show -(1 - s) = (-1 : ℂ) - (-s) by ring,
        Complex.cpow_sub _ _ hqℂ, Complex.cpow_neg_one, div_eq_mul_inv, mul_zpow,
        inv_zpow, zpow_neg]
      rw [inv_zpow]
    rw [h]
    exact Submodule.smul_mem _ _ (laurentPower_mem q (-n))
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact Submodule.add_mem _ hf hg
  | smul a f _ hf => exact Submodule.smul_mem _ a hf

private lemma laurent_polynomial_fraction {q : ℕ} (hq : q ≠ 0)
    {f : ℂ → ℂ} (hf : f ∈ tateLaurentSpace q) :
    ∃ (p : ℂ[X]) (n : ℕ), ∀ s,
      f s = p.eval ((q : ℂ) ^ (-s)) / (((q : ℂ) ^ (-s)) ^ n) := by
  have hn (s : ℂ) : (q : ℂ) ^ (-s) ≠ 0 := by
    intro h
    exact hq (Nat.cast_eq_zero.mp ((Complex.cpow_eq_zero_iff _ _).mp h).1)
  rw [laurent_eq_span q hq] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨n, rfl⟩ := hg
    cases n with
    | ofNat k =>
      exact ⟨X ^ k, 0, fun s => by simp [laurentPower, zpow_natCast]⟩
    | negSucc k =>
      exact ⟨1, k + 1, fun s => by
        simp only [laurentPower, Int.negSucc_eq, ← Int.natCast_succ, zpow_neg, zpow_natCast,
          eval_one, one_div]⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, n, hp⟩ := hf
    obtain ⟨p', n', hp'⟩ := hg
    refine ⟨p * X ^ n' + p' * X ^ n, n + n', fun s => ?_⟩
    simp only [Pi.add_apply, hp, hp', eval_add, eval_mul, eval_pow, eval_X, pow_add]
    field_simp [hn]
  | smul c f _ hf =>
    obtain ⟨p, n, hp⟩ := hf
    exact ⟨C c * p, n, fun s => by
      rw [Pi.smul_apply, smul_eq_mul, hp, eval_mul, eval_C, mul_div_assoc]⟩

private lemma laurent_nonvanishing_monomial {q : ℕ} (hq : 1 < q) {f : ℂ → ℂ}
    (hf : f ∈ tateLaurentSpace q) (hn : ∀ s, f s ≠ 0) :
    ∃ (c : ℂ) (a : ℝ), c ≠ 0 ∧ 0 < a ∧ ∀ s, f s = c * (a : ℂ) ^ (-s) := by
  have hq₀ : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hqℂ : (q : ℂ) ≠ 0 := by exact_mod_cast hq₀
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hlog : Complex.log (q : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_ne_zero]
    exact (Real.log_pos hqR).ne'
  have hsurj (z : ℂ) (hz : z ≠ 0) : ∃ s : ℂ, (q : ℂ) ^ (-s) = z := by
    refine ⟨-(Complex.log z / Complex.log (q : ℂ)), ?_⟩
    rw [neg_neg, Complex.cpow_def_of_ne_zero hqℂ, mul_comm (Complex.log (q : ℂ)),
      div_mul_cancel₀ _ hlog, Complex.exp_log hz]
  obtain ⟨p, n, hp⟩ := laurent_polynomial_fraction hq₀ hf
  have hpne (z : ℂ) (hz : z ≠ 0) : p.eval z ≠ 0 := by
    obtain ⟨s, hs⟩ := hsurj z hz
    intro h
    exact hn s (by rw [hp, hs, h, zero_div])
  have hp₀ : p ≠ 0 := fun h => hpne 1 one_ne_zero (by simp [h])
  let d := p.natTrailingDegree
  obtain ⟨r, hr⟩ : X ^ d ∣ p := X_pow_dvd_iff.mpr
    (fun k hk => by
      by_contra! hk₀
      exact (not_le_of_gt hk) (natTrailingDegree_le_of_ne_zero hk₀))
  have hr0 : r.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    rw [← coeff_natTrailingDegree_ne_zero] at hp₀
    change p.coeff d ≠ 0 at hp₀
    rw [hr, mul_comm, coeff_mul_X_pow'] at hp₀
    simpa using hp₀
  have hrne (z : ℂ) : r.eval z ≠ 0 := by
    by_cases hz : z = 0
    · rwa [hz]
    intro h
    exact hpne z hz (by simp [hr, h])
  have hdeg : r.degree ≤ 0 := by
    by_contra! h
    obtain ⟨z, hz⟩ := Complex.exists_root h
    exact hrne z hz
  let k : ℤ := (d : ℤ) - n
  have ha : 0 < (q : ℝ) ^ k := zpow_pos (zero_lt_one.trans hqR) _
  refine ⟨r.coeff 0, (q : ℝ) ^ k, by simpa only [coeff_zero_eq_eval_zero] using hr0, ha,
    fun s => ?_⟩
  rw [hp, hr, eq_C_of_degree_le_zero hdeg, eval_mul, eval_pow, eval_X, eval_C, mul_comm,
    mul_div_assoc, ← zpow_natCast, ← zpow_natCast (n := n), ← zpow_sub₀]
  · have harg : (q : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg q)
    rw [Complex.ofReal_zpow, Complex.ofReal_natCast,
      ← Complex.cpow_int_mul' (by simp [harg, Real.pi_pos]) (by simp [harg, Real.pi_pos.le]),
      Complex.cpow_int_mul]
    simp [k]
  · exact fun h => hqℂ ((Complex.cpow_eq_zero_iff _ _).mp h).1

end LaurentMonomial

section Symmetry

open NumberField Filter
open scoped NNReal ENNReal Pointwise

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

local notation "F" => v.adicCompletion K
local notation "q" => Ideal.absNorm v.asIdeal
local notation "π" => NumberField.AdelicLevel.uniformizerUnit (𝓞 K) K v

variable [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]
  [LocallyCompactSpace (v.adicCompletion K)]
variable (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure]

private instance instMulMeasureSigmaFinite : SigmaFinite (mulMeasure μ) := by
  rw [mulMeasure]
  apply SigmaFinite.withDensity_of_ne_top
  filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_singleton (0 : F)).compl] with x hx
  exact ENNReal.inv_ne_top.mpr (by exact_mod_cast modulus_ne_zero (by simpa using hx))

private lemma withDensity_mulMeasure_eq : (mulMeasure μ).withDensity
    (fun x => (modulus x : ℝ≥0∞)) = μ := by
  have hμ₀ : μ {0} = 0 := by
    by_contra h₀
    have h : distribHaarChar F π = 1 := by
      refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ) (s := {0}) h₀
        (isCompact_singleton.measure_lt_top.ne) ?_
      simp
    rw [← modulus_coe_units, modulus_uniformizer v] at h
    have hq := residueCard_gt_one v
    have he : ((q : ℝ)⁻¹) = 1 := by
      simpa only [NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_one] using
        congrArg NNReal.toReal h
    exact ((inv_lt_one₀ (zero_lt_one.trans hq)).mpr hq).ne he
  rw [withDensity_modulus v μ]
  apply Measure.restrict_eq_self_of_ae_mem
  have h : ∀ᵐ x ∂μ, x ≠ (0 : F) := by simp [ae_iff, hμ₀]
  simpa using h

omit [MeasurableSpace F] [BorelSpace F] in
private lemma zetaWeight_dual (χ : Fˣ →* ℂˣ) (s : ℂ) (x : F) :
    zetaWeight χ s x * zetaWeight χ⁻¹ (1 - s) x = ((modulus x : ℝ) : ℂ) := by
  by_cases hx : x = 0
  · simp only [hx, zetaWeight, MulChar.map_zero, zero_mul, modulus_zero,
      NNReal.coe_zero, Complex.ofReal_zero]
  let u : Fˣ := Units.mk0 x hx
  have h₀ : ((modulus x : ℝ) : ℂ) ≠ 0 := by
    have h := modulus_ne_zero hx
    exact_mod_cast h
  change ((modulus (u : F) : ℝ) : ℂ) ≠ 0 at h₀
  unfold zetaWeight
  rw [show x = (u : F) from rfl, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe,
    MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
    mul_mul_mul_comm, mul_inv_cancel₀ (χ u).ne_zero, one_mul,
    ← Complex.cpow_add _ _ h₀, show s + (1 - s) = (1 : ℂ) by ring, Complex.cpow_one]

private lemma mulMeasure_integral_comp_unit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : Fˣ) (g : F → E) :
    (∫ y, g ((u : F) * y) ∂mulMeasure μ) = ∫ y, g y ∂mulMeasure μ := by
  let e := MeasurableEquiv.mulLeft₀ (u : F) u.ne_zero
  have h := e.measurableEmbedding.integral_map g (μ := mulMeasure μ)
  rwa [MeasurableEquiv.coe_mulLeft₀, map_mul_mulMeasure v μ, eq_comm] at h

private lemma mulMeasure_integrable_comp_unit {E : Type*} [NormedAddCommGroup E]
    (u : Fˣ) {g : F → E} (hg : Integrable g (mulMeasure μ)) :
    Integrable (fun y => g ((u : F) * y)) (mulMeasure μ) := by
  let e := MeasurableEquiv.mulLeft₀ (u : F) u.ne_zero
  apply (e.measurableEmbedding.integrable_map_iff).mp
  rwa [MeasurableEquiv.coe_mulLeft₀, map_mul_mulMeasure v μ]

private lemma zeta_pair_integral {χ : Fˣ →* ℂˣ} {s : ℂ} {f g : F → ℂ}
    (hf : f ∈ testSpace F) (hg : g ∈ testSpace F)
    (hχ : Continuous χ) (hχ' : Continuous χ⁻¹)
    (hfi : Integrable (fun x => f x * zetaWeight χ s x) (mulMeasure μ))
    (hgi : Integrable (fun x => g x * zetaWeight χ⁻¹ (1 - s) x) (mulMeasure μ)) :
    localZeta μ f χ s * localZeta μ g χ⁻¹ (1 - s) =
      ∫ z, (∫ x, f x * g (x * z) ∂μ) * zetaWeight χ⁻¹ (1 - s) z ∂mulMeasure μ := by
  let ν := mulMeasure μ
  have instSigmaFiniteNu : SigmaFinite ν := instMulMeasureSigmaFinite v μ
  let W := fun x => f x * zetaWeight χ s x
  let V := fun x => g x * zetaWeight χ⁻¹ (1 - s) x
  let G := fun x y : F => W x * V (x * y)
  have ha : ∀ᵐ x ∂ν, x ≠ 0 := by simp [ae_iff, ν, mulMeasure_singleton_zero]
  have hmW : Measurable W := hf.1.continuous.measurable.mul (zetaWeight_measurable v hχ s)
  have hmV : Measurable V :=
    hg.1.continuous.measurable.mul (zetaWeight_measurable v hχ' (1 - s))
  have hGm : Measurable (Function.uncurry G) :=
    (hmW.comp measurable_fst).mul (hmV.comp (measurable_fst.mul measurable_snd))
  have hG : Integrable (Function.uncurry G) (ν.prod ν) := by
    apply (integrable_prod_iff hGm.aestronglyMeasurable).2
    constructor
    · filter_upwards [ha] with x hx
      change Integrable (fun y => W x * V (x * y)) ν
      exact (mulMeasure_integrable_comp_unit v μ (Units.mk0 x hx) (g := V) hgi).const_mul _
    · have h := hfi.norm.mul_const (∫ y, ‖V y‖ ∂ν)
      refine h.congr ?_
      filter_upwards [ha] with x hx
      simp only [Function.uncurry, G, norm_mul, integral_const_mul]
      rw [show (∫ y, ‖V (x * y)‖ ∂ν) = ∫ y, ‖V y‖ ∂ν from
        mulMeasure_integral_comp_unit v μ (Units.mk0 x hx) (fun y => ‖V y‖)]
      rw [show ‖W x‖ = _ from norm_mul _ _]
  simp only [localZeta, mul_assoc]
  change (∫ x, W x ∂ν) * (∫ y, V y ∂ν) = _
  rw [← integral_mul_const]
  calc
    (∫ x, W x * (∫ y, V y ∂ν) ∂ν) = ∫ x, (∫ y, G x y ∂ν) ∂ν := by
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      rw [show (∫ y, G x y ∂ν) = W x * ∫ y, V ((Units.mk0 x hx : Fˣ) * y) ∂ν
          from integral_const_mul _ _,
        mulMeasure_integral_comp_unit v μ (Units.mk0 x hx) V]
    _ = ∫ y, (∫ x, G x y ∂ν) ∂ν := integral_integral_swap hG
    _ = _ := by
      congr 1 with z
      have h (x : F) : G x z =
          modulus x • ((f x * g (x * z)) * zetaWeight χ⁻¹ (1 - s) z) := by
        dsimp [G, W, V]
        rw [zetaWeight_mul, NNReal.smul_def, Complex.real_smul, ← zetaWeight_dual v χ s x]
        ring
      change (∫ x, G x z ∂mulMeasure μ) = _
      simp only [h]
      rw [← integral_withDensity_eq_integral_smul (measurable_modulus v),
        withDensity_mulMeasure_eq v μ, integral_mul_const]

private lemma fourier_pair_symmetric {ψ : AddChar F ℂ} (hψ : Continuous ψ)
    (hunitary : ∀ x, ‖ψ x‖ = 1)
    {f g : F → ℂ} (hf : f ∈ testSpace F) (hg : g ∈ testSpace F) (z : F) :
    (∫ x, f x * tateFourier ψ μ g (x * z) ∂μ) =
      ∫ x, g x * tateFourier ψ μ f (x * z) ∂μ := by
  let A := fun x y : F => f x * g y * ψ (x * y * z)
  have hcA : Continuous (Function.uncurry A) := by
    exact (hf.1.continuous.comp continuous_fst |>.mul (hg.1.continuous.comp continuous_snd)).mul
      (hψ.comp ((continuous_fst.mul continuous_snd).mul continuous_const))
  have hfi : Integrable f μ := hf.1.continuous.integrable_of_hasCompactSupport hf.2
  have hgi : Integrable g μ := hg.1.continuous.integrable_of_hasCompactSupport hg.2
  have hi : Integrable (Function.uncurry A) (μ.prod μ) := by
    apply (hfi.mul_prod hgi).mono hcA.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by simp [Function.uncurry, A, hunitary]
  simp only [tateFourier_apply, ← integral_const_mul]
  calc
    _ = ∫ x, (∫ y, A x y ∂μ) ∂μ := by
      congr 1 with x
      congr 1 with y
      simp only [A]
      rw [show y * (x * z) = x * y * z by ring]
      exact (mul_assoc _ _ _).symm
    _ = ∫ y, (∫ x, A x y ∂μ) ∂μ :=
      integral_integral_swap hi
    _ = _ := by
      congr 1 with x
      congr 1 with y
      simp only [A]
      rw [show y * (x * z) = y * x * z by ring, mul_comm (f y), mul_assoc]

private lemma zeta_symmetry {ψ : AddChar F ℂ} (hψ : Continuous ψ) (hψ₀ : ψ ≠ 1)
    (hunitary : ∀ x, ‖ψ x‖ = 1)
    {χ : Fˣ →* ℂˣ} (hχ : Continuous χ) {s : ℂ}
    (hadm : IsLocalZetaAdmissible μ ψ χ s) {f g : F → ℂ}
    (hf : f ∈ testSpace F) (hg : g ∈ testSpace F) :
    localZeta μ f χ s * localZeta μ (tateFourier ψ μ g) χ⁻¹ (1 - s) =
      localZeta μ g χ s * localZeta μ (tateFourier ψ μ f) χ⁻¹ (1 - s) := by
  have hχ' : Continuous ⇑χ⁻¹ := hχ.inv
  have pair (f g : F → ℂ) (hf : f ∈ testSpace F) (hg : g ∈ testSpace F) :=
    zeta_pair_integral v μ hf (tateFourier_mem v hψ hψ₀ μ hg) hχ hχ'
      (by simpa only [zetaWeight, mul_assoc] using hadm.integrable_zeta f hf)
      (by simpa only [zetaWeight, mul_assoc] using hadm.integrable_zeta_fourier g hg)
  rw [pair f g hf hg, pair g f hg hf]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z =>
    congrArg (· * _) (fourier_pair_symmetric v μ hψ hunitary hf hg z))

end Symmetry

/-- Tate's local functional equation, for the finite-place completion `F = Kᵥ` of a
number field `K`, with residue cardinality `q = N(v)`. This is the finite-completion
instance of the characteristic-zero nonarchimedean statement. The continuous
quasicharacter has a unique real modulus exponent. The nontrivial continuous unitary
additive character uses the positive Fourier kernel; self-duality of the additive
Haar measure is expressed by Fourier inversion on Schwartz–Bruhat functions.

For each positive scale `t` of the multiplicative measure `mulMeasure μ`, both `χ`
and `χ⁻¹` have entire normalized continuations, with absolute convergence and
holomorphy in their respective half-planes. The normalized functions span
`ℂ[q^s, q^{-s}]` and contain `1`. Multiplying the entire continuation by
`localLFactorAt` gives a meromorphic representative of the continued integral.
The same meromorphic gamma and entire nowhere-zero epsilon factors work for every
test function and every multiplicative scale; epsilon is `c a^{-s}` with `c ≠ 0`
and `a > 0`. The normalized equation holds pointwise, and the unnormalized equation
and gamma/L-factor relation hold as meromorphic germs. The latter also holds
pointwise away from both L-factor poles. The existing gamma and epsilon predicates
are asserted only in the simultaneous convergence strip.

The reciprocal L-factor is entire, and the L-factor is nonzero on a punctured
neighborhood of every parameter. This expresses meromorphic nonvanishing: the
prerequisite's totalized inverse is zero at poles, so global pointwise
nonvanishing is not asserted.

Sources: J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*
(1950; in *Algebraic Number Theory*, 1967), §§2.4–2.5, Theorem 2.4.1;
D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields* (1999),
Chapter 7, §7.1, Theorem 7-3 and Proposition 7-4,
https://doi.org/10.1007/978-1-4757-3085-2;
D. Bump, *Automorphic Forms and Representations* (1997), §3.1,
https://doi.org/10.1017/CBO9780511609572. -/
public theorem tate_local_functional_equation (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]
    [LocallyCompactSpace (v.adicCompletion K)]
    (χ : (v.adicCompletion K)ˣ →* ℂˣ) (hχ : Continuous χ)
    (ψ : AddChar (v.adicCompletion K) ℂ) (hψ : Continuous ψ) (hψ₀ : ψ ≠ 1)
    (hunitary : ∀ x, ‖ψ x‖ = 1)
    (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure]
    (hself : ∀ f ∈ testSpace (v.adicCompletion K),
      tateFourier ψ μ (tateFourier ψ μ f) = fun x => f (-x)) :
    let F := v.adicCompletion K
    let L := localLFactorAt K v
    ∃ σ : ℝ,
      (∀ u : Fˣ, ‖(χ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ σ) ∧
      (∀ τ : ℝ, (∀ u : Fˣ, ‖(χ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ τ) → τ = σ) ∧
    ∃ (A B : ℝ → (F → ℂ) → ℂ → ℂ) (γ ε : ℂ → ℂ) (c : ℂ) (a : ℝ),
      Meromorphic γ ∧ Differentiable ℂ ε ∧ c ≠ 0 ∧ 0 < a ∧
      (∀ s, ε s = c * (a : ℂ) ^ (-s) ∧ ε s ≠ 0) ∧
      (∀ f ∈ testSpace F, tateFourier ψ μ f ∈ testSpace F) ∧
      (∀ η ∈ ({χ, χ⁻¹} : Set (Fˣ →* ℂˣ)),
        Differentiable ℂ (fun s => (L η s)⁻¹) ∧
        ∀ s : ℂ, ∀ᶠ z in 𝓝[≠] s, L η z ≠ 0) ∧
      (∀ s : ℂ,
        (fun z => γ z) =ᶠ[𝓝[≠] s]
          (fun z => ε z * L χ⁻¹ (1 - z) / L χ z)) ∧
      (∀ s : ℂ, L χ s ≠ 0 → L χ⁻¹ (1 - s) ≠ 0 →
        γ s = ε s * L χ⁻¹ (1 - s) / L χ s) ∧
      (∀ s : ℂ, -σ < s.re → s.re < 1 - σ →
        IsLocalGammaFactor μ ψ χ s (γ s) ∧
        IsLocalEpsilonFactorAt K v μ ψ χ s (ε s)) ∧
      ∀ t : ℝ, 0 < t →
        IsTateZetaContinuation K v μ χ σ t (A t) ∧
        IsTateZetaContinuation K v μ χ⁻¹ (-σ) t (B t) ∧
        (∀ f ∈ testSpace F, ∀ s : ℂ,
          A t f s = (t : ℂ) * A 1 f s ∧ B t f s = (t : ℂ) * B 1 f s) ∧
        (∀ f ∈ testSpace F, ∀ s : ℂ,
          B t (tateFourier ψ μ f) (1 - s) = ε s * A t f s) ∧
        (∀ f ∈ testSpace F, ∀ s : ℂ,
          (fun z => B t (tateFourier ψ μ f) (1 - z) * L χ⁻¹ (1 - z))
            =ᶠ[𝓝[≠] s] (fun z => γ z * (A t f z * L χ z)))
    := by
  classical
  dsimp only
  let F := v.adicCompletion K
  let L := localLFactorAt K v
  let T := tateFourier ψ μ
  obtain ⟨σ, hσ, huniq⟩ := exists_modulus_exponent v hχ
  have hχ' : Continuous ⇑χ⁻¹ := hχ.inv
  have hσ' (u : Fˣ) : ‖(χ⁻¹ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ (-σ) := by
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hσ,
      Real.rpow_neg (NNReal.coe_nonneg _)]
  obtain ⟨A, hA, hscaleA⟩ := exists_scaled_continuation v μ hχ hσ
  obtain ⟨B, hB, hscaleB⟩ := exists_scaled_continuation v μ hχ' hσ'
  have ha := hA 1 zero_lt_one
  have hb := hB 1 zero_lt_one
  have hT (f : F → ℂ) (hf : f ∈ testSpace F) : T f ∈ testSpace F :=
    tateFourier_mem v hψ hψ₀ μ hf
  obtain ⟨e, he, heA⟩ := ha.contains_one
  let ε := fun s : ℂ => B 1 (T e) (1 - s)
  let γ := fun s : ℂ => ε s * L χ⁻¹ (1 - s) / L χ s
  have dsub : Differentiable ℂ (fun s : ℂ => 1 - s) := (differentiable_const _).sub
    differentiable_id
  have dε : Differentiable ℂ ε := (hb.normalized_entire _ (hT e he)).comp dsub
  have adm (s : ℂ) (hs : -σ < s.re) (hs' : s.re < 1 - σ) :
      IsLocalZetaAdmissible μ ψ χ s := by
    refine ⟨hψ, hψ₀, hχ, ?_, ?_⟩
    · intro f hf
      simpa using ha.absolute_convergence f hf s hs
    · intro f hf
      have hs₁ : - -σ < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
      simpa using hb.absolute_convergence _ (hT f hf) _ hs₁
  have eqn (f : F → ℂ) (hf : f ∈ testSpace F) :
      (fun s : ℂ => B 1 (T f) (1 - s)) = fun s => ε s * A 1 f s := by
    have dl := (hb.normalized_entire _ (hT f hf)).comp dsub
    have dr := dε.mul (ha.normalized_entire _ hf)
    apply AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => dl.analyticAt z)
      (fun z _ => dr.analyticAt z) (z₀ := ((1 / 2 - σ : ℝ) : ℂ))
    have ho : IsOpen {s : ℂ | -σ < s.re ∧ s.re < 1 - σ} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hm : ((1 / 2 - σ : ℝ) : ℂ) ∈ {s : ℂ | -σ < s.re ∧ s.re < 1 - σ} := by
      change -σ < 1 / 2 - σ ∧ 1 / 2 - σ < 1 - σ
      constructor <;> linarith
    filter_upwards [ho.mem_nhds hm] with s hs
    obtain ⟨hl, hr⟩ := hs
    have hr' : - -σ < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hZ := zeta_symmetry v μ hψ hψ₀ hunitary hχ (adm s hl hr) he hf
    have heZ := ha.agrees e he s hl
    rw [heA] at heZ
    simp only [Pi.one_apply, Complex.ofReal_one, one_mul] at heZ
    have heZ' : localZeta μ e χ s = L χ s := by
      simpa using ((eq_div_iff (ha.l_regular _ hl)).mp heZ).symm
    rw [heZ'] at hZ
    change B 1 (T f) (1 - s) = B 1 (T e) (1 - s) * A 1 f s
    rw [hb.agrees _ (hT f hf) _ hr', hb.agrees _ (hT e he) _ hr', ha.agrees _ hf _ hl]
    simp only [Complex.ofReal_one, one_mul]
    field_simp [ha.l_regular _ hl, hb.l_regular _ hr']
    linear_combination hZ
  obtain ⟨g, hg, hgB⟩ := hb.contains_one
  let g' := fun x : F => g (-x)
  have hg' : g' ∈ testSpace F := by simpa [g'] using test_dilate v hg (-1)
  have hinv : T (T g') = g := by simpa [T, g'] using hself g' hg'
  have hε (s : ℂ) : ε s ≠ 0 := by
    intro hz
    have h := congrFun (eqn _ (hT g' hg')) s
    change B 1 (T (T g')) (1 - s) = ε s * A 1 (T g') s at h
    simp [hinv, hgB, hz] at h
  have hmem : B 1 (T e) ∈ tateLaurentSpace (Ideal.absNorm v.asIdeal) := by
    rw [← hb.span]
    exact Submodule.subset_span ⟨T e, hT e he, rfl⟩
  have hq := NumberField.HeightOneSpectrum.one_lt_absNorm v
  obtain ⟨c, a, hc, hap, hform⟩ := laurent_nonvanishing_monomial hq
    (laurent_reflect hq.pos.ne' hmem) hε
  refine ⟨σ, hσ, huniq, A, B, γ, ε, c, a, ?_, dε, hc, hap, fun s => ⟨hform s, hε s⟩,
    hT, ?_, fun _ => Filter.EventuallyEq.rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · have d := (reciprocal_L_entire v χ⁻¹).comp dsub
    intro s
    have hd := (d.analyticAt s).meromorphicAt.inv
    change MeromorphicAt (fun z : ℂ => ((L χ⁻¹ (1 - z))⁻¹)⁻¹) s at hd
    simp only [inv_inv] at hd
    have h := ((dε.analyticAt s).meromorphicAt.mul hd).mul
      ((reciprocal_L_entire v χ).analyticAt s).meromorphicAt
    change MeromorphicAt (fun z => ε z * L χ⁻¹ (1 - z) * (L χ z)⁻¹) s at h
    simpa only [γ, div_eq_mul_inv] using h
  · intro η hη
    rcases Set.mem_insert_iff.mp hη with rfl | hη
    · exact ⟨reciprocal_L_entire v _, L_eventually_ne_zero v _ hσ⟩
    · obtain rfl := Set.mem_singleton_iff.mp hη
      exact ⟨reciprocal_L_entire v _, L_eventually_ne_zero v _ hσ'⟩
  · intro s hl hr
    have hs : - -σ < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hL := ha.l_regular s hl
    have hL' := hb.l_regular _ hs
    have hγ : IsLocalGammaFactor μ ψ χ s (γ s) := by
      refine ⟨adm s hl hr, fun f hf => ?_⟩
      have h := congrFun (eqn f hf) s
      change B 1 (T f) (1 - s) = ε s * A 1 f s at h
      rw [hb.agrees _ (hT f hf) _ hs, ha.agrees _ hf _ hl] at h
      simp only [Complex.ofReal_one, one_mul] at h
      dsimp only [γ, L]
      field_simp [hL, hL'] at h ⊢
      linear_combination h
    refine ⟨hγ, γ s, hγ, ?_⟩
    dsimp only [γ, L]
    field_simp
  · intro t ht
    have htEq (f : F → ℂ) (hf : f ∈ testSpace F) (s : ℂ) :
        B t (T f) (1 - s) = ε s * A t f s := by
      rw [hscaleB, hscaleA, congrFun (eqn f hf) s]
      ring
    refine ⟨hA t ht, hB t ht, fun f _ s => ⟨hscaleA t f s, hscaleB t f s⟩, htEq, ?_⟩
    intro f hf s
    filter_upwards [L_eventually_ne_zero v χ hσ s] with z hz
    change B t (T f) (1 - z) * L χ⁻¹ (1 - z) = γ z * (A t f z * L χ z)
    rw [htEq f hf z]
    dsimp only [γ, L]
    field_simp

end LanglandsTunnell.TateLocal
