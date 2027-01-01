/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import MathlibExt.Analysis.SphereRestrictionExponentLowerBoundThreeHolds
public import MathlibExt.Analysis.SphereRestrictionExponentUpperBoundInfinityHolds

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import MathlibExt.Analysis.SpecialFunctions.VanDerCorputDerivativeTests

@[expose] public section

/-!
# Tao--Vargas--Vega's upper bound for the unit two-sphere restriction exponent

This file defines the bound `C₄₆ ≤ 4 - 2/9` for the restriction exponent `C₄₆` of the unit
two-sphere, and proves it. The proof establishes the estimate
`MathlibExt.Analysis.SphereRestrictionExponentWanted.ExtensionEstimate` at the exponent `15 / 4`,
which is smaller than `4 - 2/9 = 34/9`. It does not follow the bilinear argument of the source of
the row. Its steps are the following.

* A trilinear estimate with an arbitrarily small power loss, for three pieces of a graph with
  transverse normals. An induction on scales combines the Loomis--Whitney inequality with almost
  orthogonality in `L²`.
* A local estimate at the exponent `7 / 2`, with an arbitrarily small power loss, for all graphs
  close to the paraboloid. A broad-narrow recursion in the manner of Bourgain and Guth combines the
  trilinear estimate, biorthogonality for pairs of separated cells in a narrow strip, and parabolic
  rescaling.
* Removal of the power loss, at the cost of raising the exponent to `15 / 4`. A covering lemma
  selects a sparse family of balls, on which the decay of the surface kernel gives almost
  orthogonality.
* The passage from one small cap to the sphere, by finitely many linear isometries.

## Main definitions

* `MathlibExt.Analysis.SphereRestrictionExponentWanted.upperBoundFourSubTwoNinths`: the bound
  `C₄₆ ≤ 4 - 2/9`.

## Main results

* `MathlibExt.Analysis.SphereRestrictionExponentWanted.upperBoundFourSubTwoNinths_holds`: the bound
  holds.

## References

* T. Tao, A. Vargas and L. Vega, A bilinear approach to the restriction and Kakeya conjectures,
  J. Amer. Math. Soc. 11 (1998), no. 4, 967–1000.
* J. Bourgain and L. Guth, Bounds on oscillatory integral operators based on multilinear estimates,
  Geom. Funct. Anal. 21 (2011), no. 6, 1239–1295.

Frozen source: Optimization Problems `constants/46a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`.
-/

noncomputable section

open scoped ENNReal NNReal FourierTransform ContDiff
open MeasureTheory Set

namespace MathlibExt.Analysis.SphereRestrictionExponentWanted

/-- Tao--Vargas--Vega's row: `C₄₆ ≤ 4 - 2/9`. -/
def upperBoundFourSubTwoNinths : Prop :=
  restrictionExponent ≤ (4 : ENNReal) - 2 / 9

private abbrev V := Fin 3 → ℝ
private abbrev P := Fin 2 → ℝ

/-- The character `t ↦ exp (2πit)`. -/
private def ee (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private theorem ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  simp only [ee, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem ee_zero : ee 0 = 1 := by simp [ee]

private theorem norm_ee (t : ℝ) : ‖ee t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem enorm_ee (t : ℝ) : ‖ee t‖ₑ = 1 := by
  rw [← ofReal_norm, norm_ee, ENNReal.ofReal_one]

@[fun_prop]
private theorem continuous_ee : Continuous ee := by
  unfold ee
  fun_prop

private theorem conj_ee (t : ℝ) : (starRingEnd ℂ) (ee t) = ee (-t) := by
  simp only [ee, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem ee_mul_neg (t : ℝ) : ee t * ee (-t) = 1 := by
  rw [← ee_add, add_neg_cancel, ee_zero]

private theorem fourierInv_eq_ee (f : ℝ → ℂ) (t : ℝ) : 𝓕⁻ f t = ∫ ζ, f ζ * ee (t * ζ) := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  simp [ee, mul_comm]

private theorem schwartz_decay (f : SchwartzMap ℝ ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, ‖f t‖ ≤ C / (1 + t ^ 2) ^ 4 := by
  obtain ⟨C0, hC0, h0⟩ := f.decay 0 0
  obtain ⟨C1, hC1, h1⟩ := f.decay 8 0
  refine ⟨8 * (C0 + C1), by positivity, fun t ↦ ?_⟩
  · have h0' := h0 t
    have h1' := h1 t
    simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Real.norm_eq_abs] at h0' h1'
    rw [show |t| ^ 8 = (t ^ 2) ^ 4 by rw [← sq_abs t]; ring] at h1'
    rw [le_div_iff₀ (by positivity)]
    have hs : 0 ≤ t ^ 2 := sq_nonneg t
    have key : (1 + t ^ 2) ^ 4 ≤ 8 * (1 + (t ^ 2) ^ 4) := by
      nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg ((t ^ 2) ^ 2 - 1),
        mul_nonneg hs (sq_nonneg (t ^ 2 - 1)), mul_nonneg hs hs,
        mul_nonneg (mul_nonneg hs hs) (sq_nonneg (t ^ 2 - 1))]
    nlinarith [norm_nonneg (f t), mul_le_mul_of_nonneg_left key (norm_nonneg (f t))]

/-- A reproducing kernel for functions with frequencies in `[-1, 1]`. -/
private theorem exists_repro : ∃ ψ : ℝ → ℂ, Continuous ψ ∧
    (∃ C : ℝ, 0 < C ∧ ∀ t, ‖ψ t‖ ≤ C / (1 + t ^ 2)) ∧
    ∀ ζ, |ζ| ≤ 1 → ∫ t, ψ t * ee (t * ζ) = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let χ : ℝ → ℂ := fun x ↦ (b x : ℂ)
  have h1 : HasCompactSupport χ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have h2 : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp b.contDiff
  let f : SchwartzMap ℝ ℂ := h1.toSchwartzMap h2
  obtain ⟨C, hC, hd⟩ := schwartz_decay (𝓕 f)
  refine ⟨((𝓕 f : SchwartzMap ℝ ℂ) : ℝ → ℂ), (𝓕 f : SchwartzMap ℝ ℂ).continuous,
    ⟨C, hC, fun t ↦ (hd t).trans ?_⟩, fun ζ hζ ↦ ?_⟩
  · gcongr
    exact le_self_pow₀ (by nlinarith [sq_nonneg t]) (by norm_num)
  · have e := congrArg (fun g : SchwartzMap ℝ ℂ ↦ g ζ)
      (FourierTransform.fourierInv_fourier_eq f : 𝓕⁻ (𝓕 f : SchwartzMap ℝ ℂ) = f)
    simp only [SchwartzMap.fourierInv_coe, fourierInv_eq_ee] at e
    simp only [mul_comm ζ] at e
    rw [e]
    have : b ζ = 1 := b.one_of_mem_closedBall (by simpa [b] using hζ)
    simp [f, χ, this]

/-- A weight whose square modulus has compactly supported Fourier transform. -/
private theorem exists_bump : ∃ (β : ℝ → ℝ) (h : ℝ → ℂ), Continuous β ∧
    (∀ ζ, 1 / 6 ≤ |ζ| → β ζ = 0) ∧ (∃ C : ℝ, 0 < C ∧ ∀ ζ, |β ζ| ≤ C) ∧ Continuous h ∧
    (∀ t, h t = ∫ ζ, (β ζ : ℂ) * ee (t * ζ)) ∧ (∀ t, |t| ≤ 1 → 1 ≤ ‖h t‖) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ t, ‖h t‖ ≤ C / (1 + t ^ 2) ^ 4) ∧
    ∀ u, ∫ t, ((‖h t‖ ^ 2 : ℝ) : ℂ) * ee (t * u) = ∫ ζ, ((β ζ * β (ζ - u) : ℝ) : ℂ) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 12, 1 / 6, by norm_num, by norm_num⟩
  let β : ℝ → ℝ := fun x ↦ 2 * b.normed volume x
  have hβc : Continuous β := continuous_const.mul b.continuous_normed
  have hsupp : ∀ ζ, 1 / 6 ≤ |ζ| → β ζ = 0 := by
    intro ζ hζ
    have : ζ ∉ Function.support (b.normed volume) := by
      rw [b.support_normed_eq]
      simpa [b] using hζ
    simp [β, Function.notMem_support.1 this]
  have hcs : HasCompactSupport β := b.hasCompactSupport_normed.mul_left
  have hβs : ContDiff ℝ ∞ β := contDiff_const.mul b.contDiff_normed
  have hsm : ∀ u : ℝ, ContDiff ℝ ∞ (fun x ↦ (β (x - u) : ℂ)) := fun u ↦
    Complex.ofRealCLM.contDiff.comp (hβs.comp (contDiff_id.sub contDiff_const))
  have hcsu : ∀ u : ℝ, HasCompactSupport (fun x ↦ (β (x - u) : ℂ)) := fun u ↦
    (hcs.comp_homeomorph (Homeomorph.subRight u)).comp_left Complex.ofReal_zero
  let f : ℝ → SchwartzMap ℝ ℂ := fun u ↦
    (hcsu u).toSchwartzMap (hsm u)
  have hf : ∀ u x, f u x = (β (x - u) : ℂ) := fun u x ↦ rfl
  have hinv : ∀ u t, (𝓕⁻ (f u)) t = ∫ ζ, (β (ζ - u) : ℂ) * ee (t * ζ) := by
    intro u t
    rw [SchwartzMap.fourierInv_coe, fourierInv_eq_ee]
    rfl
  have hinv0 : ∀ t, (𝓕⁻ (f 0)) t = ∫ ζ, (β ζ : ℂ) * ee (t * ζ) := by
    intro t
    simpa using hinv 0 t
  have hint : Integrable β := hβc.integrable_of_hasCompactSupport hcs
  have hβ0 : ∀ ζ, 0 ≤ β ζ := fun ζ ↦ mul_nonneg zero_le_two (b.nonneg_normed ζ)
  obtain ⟨C, hC, hd⟩ := schwartz_decay (𝓕⁻ (f 0))
  refine ⟨β, ((𝓕⁻ (f 0) : SchwartzMap ℝ ℂ) : ℝ → ℂ), hβc, hsupp, ?_,
    (𝓕⁻ (f 0) : SchwartzMap ℝ ℂ).continuous, hinv0, ?_, ⟨C, hC, hd⟩, ?_⟩
  · obtain ⟨C, hC⟩ := hβc.bounded_above_of_compact_support hcs
    exact ⟨C + 1, by linarith [(norm_nonneg _).trans (hC 0)], fun ζ ↦ (hC ζ).trans (by linarith)⟩
  · intro t ht
    rw [hinv0]
    refine le_trans ?_ (Complex.re_le_norm _)
    have hi : Integrable (fun ζ ↦ (β ζ : ℂ) * ee (t * ζ)) := by
      refine hint.ofReal.mul_bdd (c := 1) ?_ (ae_of_all _ fun ζ ↦ (norm_ee _).le)
      exact (continuous_ee.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hi]
    have h1 : (1 : ℝ) = ∫ ζ, β ζ * (1 / 2) := by
      rw [integral_mul_const, integral_const_mul, b.integral_normed]
      norm_num
    rw [h1]
    refine integral_mono (hint.mul_const _) (Complex.reCLM.integrable_comp hi) fun ζ ↦ ?_
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]
    by_cases hζ : 1 / 6 ≤ |ζ|
    · simp [hsupp ζ hζ]
    · push Not at hζ
      refine mul_le_mul_of_nonneg_left ?_ (hβ0 ζ)
      rw [ee, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs, ← Real.cos_pi_div_three]
      have h2 : |2 * Real.pi * (t * ζ)| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_mul t, abs_of_pos Real.two_pi_pos]
        have : |t| * |ζ| ≤ 1 * (1 / 6) := by gcongr
        nlinarith [Real.pi_pos]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h2
  · intro u
    have key := SchwartzMap.integral_inner_fourier_fourier (𝓕⁻ (f 0)) (𝓕⁻ (f u))
    simp only [FourierTransform.fourier_fourierInv_eq] at key
    have hr : ∀ t, inner ℂ ((𝓕⁻ (f 0)) t) ((𝓕⁻ (f u)) t) =
        ((‖(𝓕⁻ (f 0)) t‖ ^ 2 : ℝ) : ℂ) * ee (t * u) := by
      intro t
      have : (𝓕⁻ (f u)) t = (𝓕⁻ (f 0)) t * ee (t * u) := by
        rw [hinv, hinv0, ← integral_mul_const,
          ← integral_sub_right_eq_self (fun ζ ↦ (β ζ : ℂ) * ee (t * ζ) * ee (t * u)) u]
        refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
        simp only [mul_assoc, ← ee_add]
        ring_nf
      rw [this, RCLike.inner_apply, mul_comm, ← mul_assoc, Complex.conj_mul']
      push_cast
      ring
    simp only [hr] at key
    rw [← key]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    simp only [hf]
    rw [RCLike.inner_apply, sub_zero, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]

/-! ### Polynomial weights -/

/-- The weight `1 / (1 + t²)`. -/
private def om (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / (1 + t ^ 2))

@[fun_prop]
private theorem measurable_om : Measurable om := by
  unfold om
  fun_prop

private theorem om_ne_top (t : ℝ) : om t ≠ ⊤ := ENNReal.ofReal_ne_top

private theorem om_le_one (t : ℝ) : om t ≤ 1 := by
  rw [om, ENNReal.ofReal_le_one, div_le_one (by positivity)]
  nlinarith [sq_nonneg t]

private theorem lintegral_om_scale {L : ℝ} (hL : 0 < L) :
    ∫⁻ t, om (L⁻¹ * t) = ENNReal.ofReal (Real.pi * L) := by
  simp only [om]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [Measure.integral_comp_mul_left (fun t ↦ 1 / (1 + t ^ 2)) L⁻¹]
    simp only [one_div, integral_univ_inv_one_add_sq, inv_inv, smul_eq_mul, abs_of_pos hL]
    rw [mul_comm]
  · have := integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hL.ne')
    simpa [one_div] using this
  · exact ae_of_all _ fun t ↦ by positivity

private theorem om_shift (s t : ℝ) : om s ≤ ENNReal.ofReal (2 * (1 + t ^ 2)) * om (s + t) := by
  rw [om, om, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (s - t), sq_nonneg (s * t)]

private theorem om_conv {r L : ℝ} (hr : 0 < r) (hrL : r ≤ L) (x : ℝ) :
    ∫⁻ u, om (r⁻¹ * u) * om (L⁻¹ * (x - u)) ≤ ENNReal.ofReal (6 * Real.pi * r) * om (L⁻¹ * x) := by
  have hL : 0 < L := hr.trans_le hrL
  have pt : ∀ u, om (r⁻¹ * u) * om (L⁻¹ * (x - u)) ≤
      om (L⁻¹ * x) * (ENNReal.ofReal (2 * (r / L) ^ 2) * om (L⁻¹ * (x - u)) +
        ENNReal.ofReal 4 * om (r⁻¹ * u)) := by
    intro u
    simp only [om]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set a := r⁻¹ * u with ha
    set b := L⁻¹ * (x - u) with hb
    set q := r / L with hq
    have hx : L⁻¹ * x = b + q * a := by
      rw [ha, hb, hq]; field_simp; ring
    rw [hx]
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := (div_le_one hL).2 hrL
    have hA : 0 < 1 + a ^ 2 := by positivity
    have hB : 0 < 1 + b ^ 2 := by positivity
    have hC : 0 < 1 + (b + q * a) ^ 2 := by positivity
    have e : 1 / (1 + (b + q * a) ^ 2) * (2 * q ^ 2 * (1 / (1 + b ^ 2)) + 4 * (1 / (1 + a ^ 2))) =
        (2 * q ^ 2 * (1 + a ^ 2) + 4 * (1 + b ^ 2)) /
          ((1 + (b + q * a) ^ 2) * ((1 + a ^ 2) * (1 + b ^ 2))) := by
      field_simp
    rw [e, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 1 + (b + q * a) ^ 2 ≤ 2 * q ^ 2 * (1 + a ^ 2) + 4 * (1 + b ^ 2) := by
      nlinarith [sq_nonneg (b - q * a), sq_nonneg q]
    nlinarith [mul_le_mul_of_nonneg_right this (mul_pos hA hB).le]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_const_mul _ (by unfold om; fun_prop), mul_comm]
  gcongr
  rw [lintegral_add_left (by unfold om; fun_prop), lintegral_const_mul _ (by unfold om; fun_prop),
    lintegral_const_mul _ (by unfold om; fun_prop), lintegral_om_scale hr,
    lintegral_sub_left_eq_self (fun u ↦ om (L⁻¹ * u)) x, lintegral_om_scale hL,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 2 * (r / L) ^ 2 * (Real.pi * L) = 2 * Real.pi * r * (r / L) := by field_simp
  have h2 : r / L ≤ 1 := (div_le_one hL).2 hrL
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Real.pi * r)]

/-! ### Product weights on space -/

private theorem lintegral_insert (j : Fin 3) {F : V → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ τ : ℝ, ∫⁻ y : P, F (j.insertNth τ y) := by
  have e := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) j).symm
  rw [← e.lintegral_comp hF, Measure.volume_eq_prod, lintegral_prod]
  · rfl
  · exact (hF.comp e.measurable).aemeasurable

private theorem lintegral_two {F : P → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y = ∫⁻ a : ℝ, ∫⁻ b : ℝ, F ![a, b] := by
  have e := (volume_preserving_finTwoArrow ℝ).symm
  rw [← e.lintegral_comp hF, Measure.volume_eq_prod, lintegral_prod]
  · rfl
  · exact (hF.comp e.measurable).aemeasurable

private theorem lintegral_prod_two {f : Fin 2 → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ y : P, ∏ i, f i (y i) = ∏ i, ∫⁻ t, f i t := by
  rw [lintegral_two (by fun_prop)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [lintegral_const_mul _ (hf 1)]
  rw [lintegral_mul_const _ (hf 0)]

private theorem lintegral_prod_three {f : Fin 3 → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : V, ∏ i, f i (x i) = ∏ i, ∫⁻ t, f i t := by
  rw [lintegral_insert 0 (by fun_prop)]
  simp only [Fin.prod_univ_succAbove _ (0 : Fin 3), Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]
  simp_rw [lintegral_const_mul _ (show Measurable fun y : P ↦
    ∏ i, f ((0 : Fin 3).succAbove i) (y i) by fun_prop)]
  rw [lintegral_mul_const _ (hf 0), lintegral_prod_two (fun i ↦ hf _)]

/-- The product weight on space. -/
private def ww (x : V) : ℝ≥0∞ := ∏ i, om (x i)

/-- The factor lost when a product weight is translated. -/
private def pw (y : V) : ℝ≥0∞ := ∏ i, ENNReal.ofReal (2 * (1 + y i ^ 2))

@[fun_prop]
private theorem measurable_ww : Measurable ww := by
  unfold ww om
  fun_prop

private theorem ww_ne_top (x : V) : ww x ≠ ⊤ := ENNReal.prod_ne_top fun _ _ ↦ om_ne_top _

private theorem ww_le_one (x : V) : ww x ≤ 1 := Finset.prod_le_one fun _ _ ↦ om_le_one _

private theorem ww_shift (x y : V) : ww x ≤ pw y * ww (x + y) := by
  rw [ww, pw, ww, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun i _ ↦ om_shift _ _

private theorem lintegral_ww {L : ℝ} (hL : 0 < L) :
    ∫⁻ x, ww (L⁻¹ • x) = ENNReal.ofReal (Real.pi * L) ^ 3 := by
  simp only [ww, Pi.smul_apply, smul_eq_mul]
  rw [lintegral_prod_three (f := fun _ t ↦ om (L⁻¹ * t))
    (fun _ ↦ measurable_om.comp (measurable_const_mul _))]
  simp [lintegral_om_scale hL]

private theorem ww_conv {r L : ℝ} (hr : 0 < r) (hrL : r ≤ L) (x : V) :
    ∫⁻ u, ww (r⁻¹ • u) * ww (L⁻¹ • (x - u)) ≤
      ENNReal.ofReal (6 * Real.pi * r) ^ 3 * ww (L⁻¹ • x) := by
  simp only [ww, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib, Pi.sub_apply]
  rw [lintegral_prod_three (f := fun i t ↦ om (r⁻¹ * t) * om (L⁻¹ * (x i - t)))
    (fun i ↦ by unfold om; fun_prop)]
  calc _ ≤ ∏ i, ENNReal.ofReal (6 * Real.pi * r) * om (L⁻¹ * x i) :=
        Finset.prod_le_prod fun i _ ↦ om_conv hr hrL _
    _ = _ := by simp [Finset.prod_mul_distrib]

section

/-! ### Hölder inequalities -/

private theorem jensen_weight {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ} (hq : 1 ≤ q)
    {a b : α → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ x, a x * b x ∂μ) ^ q ≤ (∫⁻ x, a x ∂μ) ^ (q - 1) * ∫⁻ x, a x * b x ^ q ∂μ := by
  rcases hq.eq_or_lt with rfl | hq
  · simp
  have hc : (q.conjExponent).HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  have hq0 : 0 < q := by linarith
  have hc0 : 0 < q.conjExponent := hc.pos
  have e1 : ∀ x, a x * b x = a x ^ (1 / q.conjExponent) * (a x ^ (1 / q) * b x) := by
    intro x
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    have : 1 / q.conjExponent + 1 / q = 1 := by simpa [one_div] using hc.inv_add_inv_eq_one
    rw [this, ENNReal.rpow_one]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc
    (f := fun x ↦ a x ^ (1 / q.conjExponent)) (g := fun x ↦ a x ^ (1 / q) * b x)
    (by fun_prop) (by fun_prop)
  simp only [Pi.mul_apply, ← e1] at h
  have h' := ENNReal.rpow_le_rpow h hq0.le
  refine h'.trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  congr 1
  · have : 1 / q.conjExponent * q = q - 1 := by
      rw [Real.conjExponent]; field_simp
    rw [this]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hc0.ne', ENNReal.rpow_one]
  · refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one]

private theorem jensen_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ (∫⁻ x, a x ∂μ) * ∫⁻ x, a x * b x ^ 2 ∂μ := by
  have h := jensen_weight (μ := μ) (q := 2) one_le_two ha hb
  norm_num at h
  simpa using h

/-! ### Extension operators -/

/-- The Euclidean pairing on space. -/
private def dot (x a : V) : ℝ := ∑ i, x i * a i

private theorem dot_add_left (x y a : V) : dot (x + y) a = dot x a + dot y a := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private theorem dot_sub_right (x a b : V) : dot x (a - b) = dot x a - dot x b := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

/-- The vector with `j`-th coordinate `τ` and all other coordinates zero. -/
private def sg (j : Fin 3) (τ : ℝ) : V := Pi.single j τ

private theorem dot_single (j : Fin 3) (τ : ℝ) (a : V) : dot (sg j τ) a = τ * a j := by
  simp [dot, sg, Pi.single_apply, Finset.sum_ite_eq']

private theorem dot_smul_left (c : ℝ) (x a : V) : dot (c • x) a = c * dot x a := by
  simp [dot, Finset.mul_sum, mul_assoc]

@[fun_prop]
private theorem continuous_dot : Continuous fun z : V × V ↦ dot z.1 z.2 := by
  unfold dot
  fun_prop

@[fun_prop]
private theorem measurable_single (j : Fin 3) : Measurable (sg j) := by
  unfold sg
  refine measurable_pi_iff.2 fun i ↦ ?_
  by_cases h : i = j
  · subst h
    simpa using measurable_id'
  · simp [Pi.single_eq_of_ne h]

variable {X : Type*} [MeasurableSpace X] {Y : Type*} [MeasurableSpace Y]

/-- The extension of the density `f` along the phase map `Φ`. -/
private def Ext (μ : Measure X) (Φ : X → V) (f : X → ℂ) (x : V) : ℂ :=
  ∫ ξ, f ξ * ee (dot x (Φ ξ)) ∂μ

private theorem measurable_char {Φ : X → V} (hΦ : Measurable Φ) (x : V) :
    Measurable fun ξ ↦ ee (dot x (Φ ξ)) :=
  continuous_ee.measurable.comp (continuous_dot.measurable.comp (measurable_const.prodMk hΦ))

private theorem integrable_mul_char {μ : Measure X} {Φ : X → V} (hΦ : Measurable Φ) {f : X → ℂ}
    (hf : Integrable f μ) (x : V) : Integrable (fun ξ ↦ f ξ * ee (dot x (Φ ξ))) μ :=
  hf.mul_bdd (c := 1) (measurable_char hΦ x).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (norm_ee _).le)

private theorem continuous_Ext {μ : Measure X} {Φ : X → V} (hΦ : Measurable Φ) {f : X → ℂ}
    (hf : Integrable f μ) : Continuous (Ext μ Φ f) := by
  refine continuous_of_dominated (bound := fun ξ ↦ ‖f ξ‖)
    (fun x ↦ (integrable_mul_char hΦ hf x).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun ξ ↦ by simp [norm_ee]) hf.norm (ae_of_all _ fun ξ ↦ ?_)
  exact continuous_const.mul (continuous_ee.comp (continuous_dot.comp
    (continuous_id.prodMk continuous_const)))

private theorem enorm_Ext_le (μ : Measure X) (Φ : X → V) (f : X → ℂ) (x : V) :
    ‖Ext μ Φ f x‖ₑ ≤ ∫⁻ ξ, ‖f ξ‖ₑ ∂μ :=
  (eNorm_integral_le_lintegral_eNorm _).trans (by simp [eNorm_mul, enorm_ee])

private theorem norm_Ext_le (μ : Measure X) (Φ : X → V) (f : X → ℂ) (x : V) :
    ‖Ext μ Φ f x‖ ≤ ∫ ξ, ‖f ξ‖ ∂μ :=
  (norm_integral_le_integral_norm _).trans (by simp [norm_ee])

/-- The density which represents a translate of an extension. -/
private def modu (Φ : X → V) (z : V) (f : X → ℂ) (ξ : X) : ℂ := f ξ * ee (dot z (Φ ξ))

private theorem Ext_modu (μ : Measure X) (Φ : X → V) (f : X → ℂ) (z x : V) :
    Ext μ Φ (modu Φ z f) x = Ext μ Φ f (x + z) := by
  simp only [Ext, modu, mul_assoc, ← ee_add, ← dot_add_left, add_comm]

omit [MeasurableSpace X] in
private theorem enorm_modu (Φ : X → V) (z : V) (f : X → ℂ) (ξ : X) : ‖modu Φ z f ξ‖ₑ = ‖f ξ‖ₑ := by
  simp [modu, enorm_ee]

omit [MeasurableSpace X] in
private theorem norm_modu (Φ : X → V) (z : V) (f : X → ℂ) (ξ : X) : ‖modu Φ z f ξ‖ = ‖f ξ‖ := by
  simp [modu, norm_ee]

private theorem ee_ne_zero (t : ℝ) : ee t ≠ 0 := Complex.exp_ne_zero _

omit [MeasurableSpace X] in
private theorem modu_eq_zero (Φ : X → V) (z : V) (f : X → ℂ) (ξ : X) :
    modu Φ z f ξ = 0 ↔ f ξ = 0 := by
  simp [modu, ee_ne_zero]

private theorem measurable_modu {Φ : X → V} (hΦ : Measurable Φ) (z : V) {f : X → ℂ}
    (hf : Measurable f) :
    Measurable (modu Φ z f) := hf.mul (measurable_char hΦ z)

private theorem integrable_modu {μ : Measure X} {Φ : X → V} (hΦ : Measurable Φ) (z : V) {f : X → ℂ}
    (hf : Integrable f μ) : Integrable (modu Φ z f) μ := integrable_mul_char hΦ hf z

private theorem Ext_sum {ι : Type*} (s : Finset ι) (μ : Measure X) {Φ : X → V} (hΦ : Measurable Φ)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) (x : V) :
    Ext μ Φ (fun ξ ↦ ∑ i ∈ s, f i ξ) x = ∑ i ∈ s, Ext μ Φ (f i) x := by
  simp only [Ext, Finset.sum_mul]
  exact integral_finsetSum _ fun i hi ↦ integrable_mul_char hΦ (hf i hi) x

/-! ### Reproducing formulas -/

private theorem repro {μ : Measure X} [SFinite μ] {ν : Measure Y} [SFinite ν] {Φ : X → V}
    (hΦ : Measurable Φ) {f : X → ℂ} (hf : Integrable f μ) {s : Y → V} (hs : Measurable s)
    {k : Y → ℂ} (hk : Integrable k ν)
    (h1 : ∀ ξ, f ξ ≠ 0 → ∫ y, k y * ee (dot (s y) (Φ ξ)) ∂ν = 1) (x : V) :
    Ext μ Φ f x = ∫ y, k y * Ext μ Φ f (x + s y) ∂ν := by
  have hm : Measurable fun z : Y × X ↦ ee (dot (x + s z.1) (Φ z.2)) :=
    continuous_ee.measurable.comp (continuous_dot.measurable.comp
      (((measurable_const.add (hs.comp measurable_fst))).prodMk (hΦ.comp measurable_snd)))
  have hi : Integrable (fun z : Y × X ↦ k z.1 * (f z.2 * ee (dot (x + s z.1) (Φ z.2))))
      (ν.prod μ) := by
    simp only [← mul_assoc]
    exact (hk.mul_prod hf).mul_bdd (c := 1) hm.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (norm_ee _).le)
  simp only [Ext, ← integral_const_mul]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  by_cases h : f ξ = 0
  · simp [h]
  · have e : ∀ y, k y * (f ξ * ee (dot (x + s y) (Φ ξ))) =
        f ξ * ee (dot x (Φ ξ)) * (k y * ee (dot (s y) (Φ ξ))) := by
      intro y
      rw [dot_add_left, ee_add]
      ring
    simp only [e, integral_const_mul, h1 ξ h, mul_one]

private theorem repro_le {μ : Measure X} [SFinite μ] {ν : Measure Y} [SFinite ν] {Φ : X → V}
    (hΦ : Measurable Φ) {f : X → ℂ} (hf : Integrable f μ) {s : Y → V} (hs : Measurable s)
    {k : Y → ℂ} (hk : Integrable k ν)
    (h1 : ∀ ξ, f ξ ≠ 0 → ∫ y, k y * ee (dot (s y) (Φ ξ)) ∂ν = 1) (x : V) :
    ‖Ext μ Φ f x‖ₑ ≤ ∫⁻ y, ‖k y‖ₑ * ‖Ext μ Φ f (x + s y)‖ₑ ∂ν := by
  rw [repro hΦ hf hs hk h1 x]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (by simp only [eNorm_mul, le_refl])

/-- The one-dimensional reproducing kernel at scale `L` and frequency `θ`. -/
private theorem exists_kernel : ∃ C : ℝ≥0, ∀ L : ℝ, 0 < L → ∀ θ : ℝ, ∃ k : ℝ → ℂ, Continuous k ∧
    Integrable k ∧ (∀ t, ‖k t‖ₑ ≤ C * ENNReal.ofReal L⁻¹ * om (L⁻¹ * t)) ∧
    ∀ ζ, |ζ - θ| ≤ L⁻¹ → ∫ t, k t * ee (t * ζ) = 1 := by
  obtain ⟨ψ, hψc, ⟨C, hC, hψ⟩, h1⟩ := exists_repro
  refine ⟨C.toNNReal, fun L hL θ ↦ ⟨fun t ↦ (L⁻¹ : ℝ) * ψ (L⁻¹ * t) * ee (-(t * θ)), ?_, ?_, ?_,
    fun ζ hζ ↦ ?_⟩⟩
  · fun_prop
  · have hi : Integrable (fun t : ℝ ↦ (L⁻¹ : ℝ) * (C * (1 + (L⁻¹ * t) ^ 2)⁻¹)) :=
      ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hL.ne')).const_mul C).const_mul _
    refine hi.mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [norm_mul, norm_ee, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (by positivity)]
      gcongr
      simpa [div_eq_mul_inv] using hψ (L⁻¹ * t)
  · intro t
    rw [eNorm_mul, enorm_ee, mul_one, eNorm_mul, ← ofReal_norm (ψ _), ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm (C.toNNReal : ℝ≥0∞),
      mul_assoc]
    gcongr
    rw [om, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hC.le, ← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ((hψ _).trans (le_of_eq (by ring)))
  · have e : ∀ t, (L⁻¹ : ℝ) * ψ (L⁻¹ * t) * ee (-(t * θ)) * ee (t * ζ) =
        (L⁻¹ : ℝ) * (fun u ↦ ψ u * ee (u * (L * (ζ - θ)))) (L⁻¹ * t) := by
      intro t
      rw [mul_assoc, ← ee_add]
      simp only [mul_assoc]
      congr 4
      field_simp
      ring
    simp only [e]
    rw [integral_const_mul,
      Measure.integral_comp_mul_left (fun u ↦ ψ u * ee (u * (L * (ζ - θ)))), h1, inv_inv,
      abs_of_pos hL]
    · rw [Complex.real_smul, mul_one, ← Complex.ofReal_mul, inv_mul_cancel₀ hL.ne',
        Complex.ofReal_one]
    · rw [abs_mul, abs_of_pos hL]
      calc L * |ζ - θ| ≤ L * L⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hL.ne'

/-- Local constancy along a coordinate direction. -/
private theorem exists_local_line : ∃ C : ℝ≥0, ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] (Φ : X → V) (f : X → ℂ), Measurable Φ → Integrable f μ →
    ∀ (j : Fin 3) (L θ : ℝ), 0 < L → (∀ ξ, f ξ ≠ 0 → |Φ ξ j - θ| ≤ L⁻¹) → ∀ x : V,
      ‖Ext μ Φ f x‖ₑ ^ 2 ≤ C * ENNReal.ofReal L⁻¹ *
        ∫⁻ τ, om (L⁻¹ * τ) * ‖Ext μ Φ f (x + sg j τ)‖ₑ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_kernel
  refine ⟨C * C * Real.pi.toNNReal, fun μ _ Φ f hΦ hf j L θ hL hθ x ↦ ?_⟩
  obtain ⟨k, hkc, hki, hkb, hk1⟩ := hC L hL θ
  have hs := measurable_single j
  have h := repro_le hΦ hf hs hki (fun ξ hξ ↦ by
    simpa only [dot_single] using hk1 _ (hθ ξ hξ)) x
  have hE : Measurable fun τ : ℝ ↦ ‖Ext μ Φ f (x + sg j τ)‖ₑ :=
    ((continuous_Ext hΦ hf).measurable.comp (measurable_const.add hs)).eNorm
  have h2 := (pow_le_pow_left' h 2).trans (jensen_sq hkc.measurable.eNorm hE)
  refine h2.trans ?_
  have hm : ∀ c : ℝ≥0∞, ∫⁻ τ, c * om (L⁻¹ * τ) = c * ENNReal.ofReal (Real.pi * L) := by
    intro c
    rw [lintegral_const_mul _ (by fun_prop), lintegral_om_scale hL]
  have a1 : ∫⁻ τ, ‖k τ‖ₑ ≤ C * Real.pi.toNNReal := by
    refine (lintegral_mono hkb).trans (le_of_eq ?_)
    rw [hm, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    change _ = (C : ℝ≥0∞) * ENNReal.ofReal Real.pi
    congr 2
    field_simp
  have a2 : ∫⁻ τ, ‖k τ‖ₑ * ‖Ext μ Φ f (x + sg j τ)‖ₑ ^ 2 ≤ C * ENNReal.ofReal L⁻¹ *
      ∫⁻ τ, om (L⁻¹ * τ) * ‖Ext μ Φ f (x + sg j τ)‖ₑ ^ 2 := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun τ ↦ ?_
    rw [← mul_assoc]
    gcongr
    exact hkb τ
  refine (mul_le_mul' a1 a2).trans (le_of_eq ?_)
  push_cast
  ring

/-- Local constancy at scale `L` in all directions. -/
private theorem exists_local_cube : ∃ C : ℝ≥0, ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] (Φ : X → V) (f : X → ℂ), Measurable Φ → Integrable f μ →
    ∀ (L : ℝ) (θ : V), 0 < L → (∀ ξ, f ξ ≠ 0 → ∀ j, |Φ ξ j - θ j| ≤ L⁻¹) → ∀ x : V,
      ‖Ext μ Φ f x‖ₑ ≤ C * ENNReal.ofReal L⁻¹ ^ 3 *
        ∫⁻ v, ww (L⁻¹ • v) * ‖Ext μ Φ f (x + v)‖ₑ := by
  obtain ⟨C, hC⟩ := exists_kernel
  refine ⟨C ^ 3, fun μ _ Φ f hΦ hf L θ hL hθ x ↦ ?_⟩
  choose k hkc hki hkb hk1 using fun j ↦ hC L hL (θ j)
  have hi : Integrable (fun v : V ↦ ∏ j, k j (v j)) := Integrable.fintype_prod hki
  have h := repro_le hΦ hf (s := id) measurable_id hi (fun ξ hξ ↦ by
    have e : ∀ v : V, (∏ j, k j (v j)) * ee (dot (id v) (Φ ξ)) =
        ∏ j, (fun j t ↦ k j t * ee (t * Φ ξ j)) j (v j) := by
      intro v
      simp only [dot, id, Fin.prod_univ_three, Fin.sum_univ_three, ee_add]
      ring
    simp only [e]
    exact (integral_fintype_prod_eq_prod (μ := fun _ : Fin 3 ↦ (volume : Measure ℝ))
      (fun j t ↦ k j t * ee (t * Φ ξ j))).trans
        (Finset.prod_eq_one fun j _ ↦ hk1 j _ (hθ ξ hξ j))) x
  refine h.trans ?_
  have hE : Measurable fun v : V ↦ ‖Ext μ Φ f (x + v)‖ₑ :=
    ((continuous_Ext hΦ hf).measurable.comp (measurable_const.add measurable_id)).eNorm
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun v ↦ ?_
  rw [← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  have : ‖∏ j, k j (v j)‖ₑ = ∏ j, ‖k j (v j)‖ₑ := by
    simp [Fin.prod_univ_three, eNorm_mul]
  rw [this]
  calc _ ≤ ∏ j, C * ENNReal.ofReal L⁻¹ * om (L⁻¹ * v j) :=
        Finset.prod_le_prod fun j _ ↦ hkb j _
    _ = _ := by simp [Finset.prod_mul_distrib, ww, mul_pow]

end

section

variable {X : Type*} [MeasurableSpace X] {Y : Type*} [MeasurableSpace Y]

/-! ### Weighted pairings of extensions -/

private theorem pair_formula {μ : Measure X} [SFinite μ] {ν : Measure Y} [SFinite ν] {Φ : X → V}
    {Ψ : Y → V} (hΦ : Measurable Φ) (hΨ : Measurable Ψ) {f : X → ℂ} {g : Y → ℂ}
    (hf : Integrable f μ) (hg : Integrable g ν) {m : V → ℂ} (hm : Integrable m) :
    ∫ x, Ext μ Φ f x * (starRingEnd ℂ) (Ext ν Ψ g x) * m x =
      ∫ ξ, ∫ η, f ξ * (starRingEnd ℂ) (g η) * (∫ x, m x * ee (dot x (Φ ξ - Ψ η))) ∂ν ∂μ := by
  have hg' : Integrable (fun η ↦ (starRingEnd ℂ) (g η)) ν :=
    (Complex.conjLIE.integrable_comp_iff).2 hg
  have e : ∀ x, Ext μ Φ f x * (starRingEnd ℂ) (Ext ν Ψ g x) * m x =
      ∫ p : X × Y, m x * (f p.1 * (starRingEnd ℂ) (g p.2) * ee (dot x (Φ p.1 - Ψ p.2)))
        ∂(μ.prod ν) := by
    intro x
    rw [integral_const_mul, mul_comm]
    congr 1
    rw [Ext, Ext, ← integral_conj, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have ec : ee (dot x (Φ p.1 - Ψ p.2)) = ee (dot x (Φ p.1)) * ee (-dot x (Ψ p.2)) := by
      rw [dot_sub_right, sub_eq_add_neg, ee_add]
    simp only [map_mul, conj_ee, ec]
    ring
  have hch : Measurable fun z : V × (X × Y) ↦ ee (dot z.1 (Φ z.2.1 - Ψ z.2.2)) := by
    refine continuous_ee.measurable.comp (continuous_dot.measurable.comp
      (measurable_fst.prodMk ?_))
    exact (hΦ.comp (measurable_fst.comp measurable_snd)).sub
      (hΨ.comp (measurable_snd.comp measurable_snd))
  have hi : Integrable (fun z : V × (X × Y) ↦
      m z.1 * (f z.2.1 * (starRingEnd ℂ) (g z.2.2) * ee (dot z.1 (Φ z.2.1 - Ψ z.2.2))))
      (volume.prod (μ.prod ν)) := by
    simp only [← mul_assoc]
    have := (hm.mul_prod (hf.mul_prod hg')).mul_bdd (c := 1) hch.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (norm_ee _).le)
    simpa only [← mul_assoc] using this
  simp only [e]
  rw [integral_integral_swap hi]
  have e2 : ∀ p : X × Y,
      ∫ x, m x * (f p.1 * (starRingEnd ℂ) (g p.2) * ee (dot x (Φ p.1 - Ψ p.2))) =
        f p.1 * (starRingEnd ℂ) (g p.2) * ∫ x, m x * ee (dot x (Φ p.1 - Ψ p.2)) := by
    intro p
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    ring
  simp only [e2]
  refine integral_prod _ ?_
  have := hi.integral_prod_right
  simpa only [e2] using this

/-! ### The band-limited weight -/

/-- The compactly supported frequency profile of the weight. -/
private def bβ : ℝ → ℝ := exists_bump.choose

/-- The band-limited profile. -/
private def bh : ℝ → ℂ := exists_bump.choose_spec.choose

private theorem bump_spec : Continuous bβ ∧
    (∀ ζ, 1 / 6 ≤ |ζ| → bβ ζ = 0) ∧ (∃ C : ℝ, 0 < C ∧ ∀ ζ, |bβ ζ| ≤ C) ∧ Continuous bh ∧
    (∀ t, bh t = ∫ ζ, (bβ ζ : ℂ) * ee (t * ζ)) ∧ (∀ t, |t| ≤ 1 → 1 ≤ ‖bh t‖) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ t, ‖bh t‖ ≤ C / (1 + t ^ 2) ^ 4) ∧
    ∀ u, ∫ t, ((‖bh t‖ ^ 2 : ℝ) : ℂ) * ee (t * u) = ∫ ζ, ((bβ ζ * bβ (ζ - u) : ℝ) : ℂ) :=
  exists_bump.choose_spec.choose_spec

/-- The band-limited weight on space. -/
private def Hw (x : V) : ℝ := ∏ i, ‖bh (x i)‖ ^ 2

private theorem Hw_nonneg (x : V) : 0 ≤ Hw x := Finset.prod_nonneg fun _ _ ↦ by positivity

@[fun_prop]
private theorem continuous_Hw : Continuous Hw := by
  have := bump_spec.2.2.2.1
  unfold Hw
  fun_prop

private theorem one_le_Hw {x : V} (hx : ∀ i, |x i| ≤ 1) : 1 ≤ Hw x := by
  have := fun i ↦ bump_spec.2.2.2.2.2.1 (x i) (hx i)
  simp only [Hw, Fin.prod_univ_three]
  have h : ∀ i, 1 ≤ ‖bh (x i)‖ ^ 2 := fun i ↦ one_le_pow₀ (this i)
  nlinarith [h 0, h 1, h 2, mul_le_mul (h 0) (h 1) zero_le_one (by positivity),
    mul_nonneg (sub_nonneg.2 (h 0)) (sub_nonneg.2 (h 1))]

private theorem integrable_sq_bh : Integrable fun t ↦ ‖bh t‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := bump_spec.2.2.2.2.2.2.1
  have hc : Continuous bh := bump_spec.2.2.2.1
  refine (integrable_inv_one_add_sq.const_mul (C ^ 2)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  calc ‖bh t‖ ^ 2 ≤ (C / (1 + t ^ 2) ^ 4) ^ 2 := by gcongr; exact hb t
    _ = C ^ 2 * ((1 + t ^ 2) ^ 8)⁻¹ := by field_simp
    _ ≤ C ^ 2 * (1 + t ^ 2)⁻¹ := by
      gcongr
      exact le_self_pow₀ h1 (by norm_num)

private theorem integrable_prod_three {k : Fin 3 → ℝ → ℝ} (hk : ∀ j, Integrable (k j)) :
    Integrable fun v : V ↦ ∏ j, k j (v j) := Integrable.fintype_prod hk

private theorem integrable_Hw {L : ℝ} (hL : 0 < L) : Integrable fun x : V ↦ Hw (L⁻¹ • x) := by
  have h : Integrable fun t ↦ ‖bh (L⁻¹ * t)‖ ^ 2 :=
    integrable_sq_bh.comp_mul_left' (inv_ne_zero hL.ne')
  have h3 := integrable_prod_three (k := fun _ t ↦ ‖bh (L⁻¹ * t)‖ ^ 2) fun _ ↦ h
  refine h3.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Hw, Pi.smul_apply, smul_eq_mul]

/-- The Fourier transform of the scaled weight. -/
private theorem fourier_Hw {L : ℝ} (hL : 0 < L) (u : V) :
    ∫ x, ((Hw (L⁻¹ • x) : ℝ) : ℂ) * ee (dot x u) =
      ∏ i, ((L : ℂ) * ∫ ζ, ((bβ ζ * bβ (ζ - L * u i) : ℝ) : ℂ)) := by
  have e : ∀ x : V, ((Hw (L⁻¹ • x) : ℝ) : ℂ) * ee (dot x u) =
      ∏ i, (fun i t ↦ ((‖bh (L⁻¹ * t)‖ ^ 2 : ℝ) : ℂ) * ee (t * u i)) i (x i) := by
    intro x
    simp only [Hw, dot, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_three, Fin.sum_univ_three,
      ee_add]
    push_cast
    ring
  simp only [e]
  refine (integral_fintype_prod_eq_prod (μ := fun _ : Fin 3 ↦ (volume : Measure ℝ))
    (fun i t ↦ ((‖bh (L⁻¹ * t)‖ ^ 2 : ℝ) : ℂ) * ee (t * u i))).trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have e2 : ∀ t, ((‖bh (L⁻¹ * t)‖ ^ 2 : ℝ) : ℂ) * ee (t * u i) =
      (fun s ↦ ((‖bh s‖ ^ 2 : ℝ) : ℂ) * ee (s * (L * u i))) (L⁻¹ * t) := by
    intro t
    simp only
    congr 2
    field_simp
  simp only [e2]
  rw [Measure.integral_comp_mul_left (fun s ↦ ((‖bh s‖ ^ 2 : ℝ) : ℂ) * ee (s * (L * u i))),
    inv_inv, abs_of_pos hL, bump_spec.2.2.2.2.2.2.2, Complex.real_smul]

private theorem fourier_Hw_eq_zero {L : ℝ} (hL : 0 < L) {u : V} {i : Fin 3} (hi : L⁻¹ ≤ |u i|) :
    ∫ x, ((Hw (L⁻¹ • x) : ℝ) : ℂ) * ee (dot x u) = 0 := by
  rw [fourier_Hw hL]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have h1 : 1 ≤ |L * u i| := by
    rw [abs_mul, abs_of_pos hL]
    calc 1 = L * L⁻¹ := (mul_inv_cancel₀ hL.ne').symm
      _ ≤ _ := by gcongr
  have : ∀ ζ, bβ ζ * bβ (ζ - L * u i) = 0 := by
    intro ζ
    by_cases h : 1 / 6 ≤ |ζ|
    · rw [bump_spec.2.1 ζ h, zero_mul]
    · push Not at h
      rw [bump_spec.2.1 (ζ - L * u i), mul_zero]
      have := abs_sub_abs_le_abs_sub (L * u i) ζ
      rw [abs_sub_comm] at this
      linarith
  simp [this]

/-! ### Almost orthogonality -/

private theorem orth_sum_Hw {ι : Type*} (s : Finset ι) (near : ι → ι → Prop) [DecidableRel near]
    (M : ℕ)
    (hsymm : ∀ i j, near i j → near j i) (hM : ∀ i ∈ s, (s.filter (near i)).card ≤ M)
    {μ : Measure X} [SFinite μ] {Φ : X → V} (hΦ : Measurable Φ) {f : ι → X → ℂ}
    (hf : ∀ i, Integrable (f i) μ) {L : ℝ} (hL : 0 < L)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, ¬ near i j → ∀ ξ η, f i ξ ≠ 0 → f j η ≠ 0 →
      ∃ k, L⁻¹ ≤ |Φ ξ k - Φ η k|) :
    ∫⁻ x, ‖∑ i ∈ s, Ext μ Φ (f i) x‖ₑ ^ 2 * ENNReal.ofReal (Hw (L⁻¹ • x)) ≤
      M * ∑ i ∈ s, ∫⁻ x, ‖Ext μ Φ (f i) x‖ₑ ^ 2 * ENNReal.ofReal (Hw (L⁻¹ • x)) := by
  set F : ι → V → ℂ := fun i ↦ Ext μ Φ (f i) with hF
  set m : V → ℝ := fun x ↦ Hw (L⁻¹ • x) with hm
  have hmc : Continuous m := by fun_prop
  have hm0 : ∀ x, 0 ≤ m x := fun x ↦ Hw_nonneg _
  have hmi : Integrable m := integrable_Hw hL
  have hFc : ∀ i, Continuous (F i) := fun i ↦ continuous_Ext hΦ (hf i)
  have hFb : ∀ i x, ‖F i x‖ ≤ ∫ ξ, ‖f i ξ‖ ∂μ := fun i x ↦ norm_Ext_le _ _ _ _
  have hii : ∀ i j, Integrable fun x ↦ ‖F i x‖ * ‖F j x‖ * m x := by
    intro i j
    refine hmi.bdd_mul (c := (∫ ξ, ‖f i ξ‖ ∂μ) * ∫ ξ, ‖f j ξ‖ ∂μ)
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, norm_norm, norm_norm]
    exact mul_le_mul (hFb i x) (hFb j x) (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hsq : ∀ i, Integrable fun x ↦ ‖F i x‖ ^ 2 * m x := fun i ↦ by
    simpa only [sq] using hii i i
  have hc : ∀ i j, Integrable fun x ↦ F i x * (starRingEnd ℂ) (F j x) * (m x : ℂ) := by
    intro i j
    refine (hii i j).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hm0 x)]
  set E : ι → ℝ := fun i ↦ ∫ x, ‖F i x‖ ^ 2 * m x with hE
  have hvan : ∀ i ∈ s, ∀ j ∈ s, ¬ near i j →
      ∫ x, F i x * (starRingEnd ℂ) (F j x) * (m x : ℂ) = 0 := by
    intro i hi j hj hij
    refine (pair_formula hΦ hΦ (hf i) (hf j) (m := fun x ↦ (m x : ℂ)) hmi.ofReal).trans ?_
    refine (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)).trans (integral_zero _ _)
    refine (integral_congr_ae (ae_of_all _ fun η ↦ ?_)).trans (integral_zero _ _)
    by_cases h1 : f i ξ = 0
    · simp [h1]
    by_cases h2 : f j η = 0
    · simp [h2]
    obtain ⟨k, hk⟩ := hsep i hi j hj hij ξ η h1 h2
    have := fourier_Hw_eq_zero hL (u := Φ ξ - Φ η) (i := k) (by simpa using hk)
    simp only [hm, this, mul_zero]
  have hbd : ∀ i j, (∫ x, F i x * (starRingEnd ℂ) (F j x) * (m x : ℂ)).re ≤
      1 / 2 * (E i + E j) := by
    intro i j
    refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    rw [hE, ← integral_add (hsq i) (hsq j), ← integral_const_mul]
    refine integral_mono (hc i j).norm (((hsq i).add (hsq j)).const_mul _) fun x ↦ ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hm0 x)]
    nlinarith [mul_nonneg (sq_nonneg (‖F i x‖ - ‖F j x‖)) (hm0 x)]
  have hE0 : ∀ i, 0 ≤ E i := fun i ↦ integral_nonneg fun x ↦ mul_nonneg (by positivity) (hm0 x)
  have hmain : ∫ x, ‖∑ i ∈ s, F i x‖ ^ 2 * m x ≤ M * ∑ i ∈ s, E i := by
    have e : ∀ x, ((‖∑ i ∈ s, F i x‖ ^ 2 * m x : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, F i x * (starRingEnd ℂ) (F j x) * (m x : ℂ) := by
      intro x
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
        Finset.sum_mul_sum, Finset.sum_mul]
      simp only [Finset.sum_mul]
    have e' : ∫ x, ‖∑ i ∈ s, F i x‖ ^ 2 * m x =
        ∑ i ∈ s, ∑ j ∈ s, (∫ x, F i x * (starRingEnd ℂ) (F j x) * (m x : ℂ)).re := by
      rw [← Complex.ofReal_re (∫ x, ‖∑ i ∈ s, F i x‖ ^ 2 * m x), ← integral_complex_ofReal]
      simp only [e]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hc i j,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hc i j, Complex.re_sum]
    rw [e']
    have hs1 : ∀ i ∈ s, ∑ j ∈ s, (∫ x, F i x * (starRingEnd ℂ) (F j x) * (m x : ℂ)).re ≤
        ∑ j ∈ s, if near i j then 1 / 2 * (E i + E j) else 0 := by
      intro i hi
      refine Finset.sum_le_sum fun j hj ↦ ?_
      split_ifs with h
      · exact hbd i j
      · rw [hvan i hi j hj h, Complex.zero_re]
    refine (Finset.sum_le_sum hs1).trans ?_
    have split : ∑ i ∈ s, ∑ j ∈ s, (if near i j then 1 / 2 * (E i + E j) else 0) =
        1 / 2 * (∑ i ∈ s, ∑ j ∈ s, if near i j then E i else 0) +
          1 / 2 * ∑ i ∈ s, ∑ j ∈ s, if near i j then E j else 0 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    have hA : ∑ i ∈ s, ∑ j ∈ s, (if near i j then E i else 0) ≤ M * ∑ i ∈ s, E i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM i hi) (hE0 i)
    have hB : ∑ i ∈ s, ∑ j ∈ s, (if near i j then E j else 0) =
        ∑ i ∈ s, ∑ j ∈ s, if near i j then E i else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact if_congr ⟨hsymm _ _, hsymm _ _⟩ rfl rfl
    rw [split, hB]
    linarith
  have toE : ∀ G : V → ℂ, Continuous G → Integrable (fun x ↦ ‖G x‖ ^ 2 * m x) →
      ∫⁻ x, ‖G x‖ₑ ^ 2 * ENNReal.ofReal (m x) = ENNReal.ofReal (∫ x, ‖G x‖ ^ 2 * m x) := by
    intro G _ hGi
    rw [ofReal_integral_eq_lintegral_ofReal hGi
      (ae_of_all _ fun x ↦ mul_nonneg (by positivity) (hm0 x))]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hSi : Integrable fun x ↦ ‖∑ i ∈ s, F i x‖ ^ 2 * m x := by
    refine hmi.bdd_mul (c := (∑ i ∈ s, ∫ ξ, ‖f i ξ‖ ∂μ) ^ 2)
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hFb i x)
  rw [toE _ (by fun_prop) hSi]
  refine (ENNReal.ofReal_le_ofReal hmain).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hE0 i]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (toE _ (hFc i) (hsq i)).symm

end

/-! ### The Loomis--Whitney inequality -/

private theorem cs_half {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) :
    ∫⁻ x, a x ^ (1 / 2 : ℝ) * b x ^ (1 / 2 : ℝ) ∂μ ≤
      (∫⁻ x, a x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, b x ∂μ) ^ (1 / 2 : ℝ) :=
  ENNReal.lintegral_mul_norm_pow_le ha.aemeasurable hb.aemeasurable (by norm_num) (by norm_num)
    (by norm_num)

private theorem loomis_whitney_real (μ : Measure ℝ) [SFinite μ] {f g h : ℝ × ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ x, ∫⁻ y, ∫⁻ z, f (y, z) ^ (1 / 2 : ℝ) * g (x, z) ^ (1 / 2 : ℝ) * h (x, y) ^ (1 / 2 : ℝ)
        ∂μ ∂μ ∂μ ≤
      (∫⁻ y, ∫⁻ z, f (y, z) ∂μ ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, ∫⁻ z, g (x, z) ∂μ ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ∫⁻ y, h (x, y) ∂μ ∂μ) ^ (1 / 2 : ℝ) := by
  have mf : Measurable fun y ↦ ∫⁻ z, f (y, z) ∂μ := hf.lintegral_prod_right'
  have mg : Measurable fun x ↦ ∫⁻ z, g (x, z) ∂μ := hg.lintegral_prod_right'
  have mh : Measurable fun x ↦ ∫⁻ y, h (x, y) ∂μ := hh.lintegral_prod_right'
  set A := (∫⁻ y, ∫⁻ z, f (y, z) ∂μ ∂μ) with hA
  have step1 : ∀ x y, ∫⁻ z, f (y, z) ^ (1 / 2 : ℝ) * g (x, z) ^ (1 / 2 : ℝ) *
      h (x, y) ^ (1 / 2 : ℝ) ∂μ ≤ (∫⁻ z, g (x, z) ∂μ) ^ (1 / 2 : ℝ) *
        ((∫⁻ z, f (y, z) ∂μ) ^ (1 / 2 : ℝ) * h (x, y) ^ (1 / 2 : ℝ)) := by
    intro x y
    rw [lintegral_mul_const _ (by fun_prop)]
    refine (mul_le_mul_left (cs_half (a := fun z ↦ f (y, z)) (b := fun z ↦ g (x, z))
      (by fun_prop) (by fun_prop)) _).trans (le_of_eq (by ring))
  have step2 : ∀ x, ∫⁻ y, ∫⁻ z, f (y, z) ^ (1 / 2 : ℝ) * g (x, z) ^ (1 / 2 : ℝ) *
      h (x, y) ^ (1 / 2 : ℝ) ∂μ ∂μ ≤ A ^ (1 / 2 : ℝ) *
        ((∫⁻ z, g (x, z) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ y, h (x, y) ∂μ) ^ (1 / 2 : ℝ)) := by
    intro x
    refine (lintegral_mono (step1 x)).trans ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    refine (mul_le_mul_right (cs_half (a := fun y ↦ ∫⁻ z, f (y, z) ∂μ)
      (b := fun y ↦ h (x, y)) mf (by fun_prop)) _).trans (le_of_eq (by ring))
  refine (lintegral_mono step2).trans ?_
  rw [lintegral_const_mul _ (by fun_prop), mul_assoc]
  exact mul_le_mul_right (cs_half mg mh) _

private theorem lintegral_three {F : V → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, F ![a, b, c] := by
  rw [lintegral_insert 0 hF]
  refine lintegral_congr fun a ↦ ?_
  rw [lintegral_two (by fun_prop)]
  refine lintegral_congr fun b ↦ lintegral_congr fun c ↦ ?_
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Loomis--Whitney on the cube `[0, L]³`, for functions independent of one coordinate. -/
private theorem loomis_whitney {L : ℝ} {H : Fin 3 → V → ℝ≥0∞} (hH : ∀ j, Measurable (H j))
    (hind : ∀ j x τ, H j (Function.update x j τ) = H j x) :
    ENNReal.ofReal L ^ (3 / 2 : ℝ) * ∫⁻ x in Icc (0 : V) (fun _ ↦ L), ∏ j, H j x ^ (1 / 2 : ℝ) ≤
      ∏ j, (∫⁻ x in Icc (0 : V) (fun _ ↦ L), H j x) ^ (1 / 2 : ℝ) := by
  set μ : Measure ℝ := volume.restrict (Icc 0 L) with hμ
  have hone : ∫⁻ _, 1 ∂μ = ENNReal.ofReal L := by simp [hμ]
  have conv : ∀ F : V → ℝ≥0∞, Measurable F → ∫⁻ x in Icc (0 : V) (fun _ ↦ L), F x =
      ∫⁻ a, ∫⁻ b, ∫⁻ c, F ![a, b, c] ∂μ ∂μ ∂μ := by
    intro F hF
    have hS : MeasurableSet (Icc (0 : V) (fun _ ↦ L)) := measurableSet_Icc
    rw [← lintegral_indicator hS, lintegral_three (hF.indicator hS)]
    rw [hμ, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun a ↦ ?_
    by_cases ha : a ∈ Icc 0 L
    · rw [indicator_of_mem ha, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun b ↦ ?_
      by_cases hb : b ∈ Icc 0 L
      · rw [indicator_of_mem hb, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun c ↦ ?_
        by_cases hc : c ∈ Icc 0 L
        · rw [indicator_of_mem hc, indicator_of_mem]
          constructor <;> intro i <;> fin_cases i <;> simp_all
        · rw [indicator_of_notMem hc, indicator_of_notMem]
          exact fun h ↦ hc ⟨h.1 2, h.2 2⟩
      · rw [indicator_of_notMem hb]
        refine (lintegral_congr fun c ↦ ?_).trans lintegral_zero
        exact indicator_of_notMem (s := Icc (0 : V) fun _ ↦ L) (fun h ↦ hb ⟨h.1 1, h.2 1⟩) _
    · rw [indicator_of_notMem ha]
      refine (lintegral_congr fun b ↦ (lintegral_congr fun c ↦ ?_).trans lintegral_zero).trans
        lintegral_zero
      exact indicator_of_notMem (s := Icc (0 : V) fun _ ↦ L) (fun h ↦ ha ⟨h.1 0, h.2 0⟩) _
  let f : ℝ × ℝ → ℝ≥0∞ := fun p ↦ H 0 ![0, p.1, p.2]
  let g : ℝ × ℝ → ℝ≥0∞ := fun p ↦ H 1 ![p.1, 0, p.2]
  let h : ℝ × ℝ → ℝ≥0∞ := fun p ↦ H 2 ![p.1, p.2, 0]
  have hf : Measurable f := (hH 0).comp (by fun_prop)
  have hg : Measurable g := (hH 1).comp (by fun_prop)
  have hh : Measurable h := (hH 2).comp (by fun_prop)
  have e0 : ∀ a b c, H 0 ![a, b, c] = f (b, c) := fun a b c ↦ by
    rw [← hind 0 ![a, b, c] 0]
    congr 1
    ext i
    fin_cases i <;> rfl
  have e1 : ∀ a b c, H 1 ![a, b, c] = g (a, c) := fun a b c ↦ by
    rw [← hind 1 ![a, b, c] 0]
    congr 1
    ext i
    fin_cases i <;> rfl
  have e2 : ∀ a b c, H 2 ![a, b, c] = h (a, b) := fun a b c ↦ by
    rw [← hind 2 ![a, b, c] 0]
    congr 1
    ext i
    fin_cases i <;> rfl
  have i0 : ∫⁻ x in Icc (0 : V) (fun _ ↦ L), H 0 x =
      ENNReal.ofReal L * ∫⁻ y, ∫⁻ z, f (y, z) ∂μ ∂μ := by
    rw [conv _ (hH 0)]
    simp only [e0, lintegral_const, ← hone, one_mul]
    rw [mul_comm]
  have i1 : ∫⁻ x in Icc (0 : V) (fun _ ↦ L), H 1 x =
      ENNReal.ofReal L * ∫⁻ y, ∫⁻ z, g (y, z) ∂μ ∂μ := by
    rw [conv _ (hH 1)]
    simp only [e1, lintegral_const, ← hone, one_mul]
    rw [lintegral_mul_const _ hg.lintegral_prod_right', mul_comm]
  have i2 : ∫⁻ x in Icc (0 : V) (fun _ ↦ L), H 2 x =
      ENNReal.ofReal L * ∫⁻ y, ∫⁻ z, h (y, z) ∂μ ∂μ := by
    rw [conv _ (hH 2)]
    simp only [e2, lintegral_const, ← hone, one_mul]
    rw [← lintegral_const_mul _ hh.lintegral_prod_right']
    refine lintegral_congr fun a ↦ ?_
    rw [lintegral_mul_const _ (by fun_prop), mul_comm]
  rw [conv _ (by fun_prop)]
  simp only [Fin.prod_univ_three, i0, i1, i2, e0, e1, e2]
  refine (mul_le_mul_right (loomis_whitney_real μ hf hg hh) _).trans (le_of_eq ?_)
  have h32 : ENNReal.ofReal L ^ (3 / 2 : ℝ) = ENNReal.ofReal L ^ (1 / 2 : ℝ) *
      ENNReal.ofReal L ^ (1 / 2 : ℝ) * ENNReal.ofReal L ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  rw [h32]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

/-! ### Orthogonality for polynomial weights -/

private theorem lintegral_sub_swap (F : V → ℝ≥0∞) (c : V) : ∫⁻ x, F (c - x) = ∫⁻ x, F x :=
  lintegral_sub_left_eq_self F c

private theorem pw_le {y : V} {A : ℝ} (hA : ∀ i, |y i| ≤ A) :
    pw y ≤ ENNReal.ofReal (2 * (1 + A ^ 2)) ^ 3 := by
  calc pw y ≤ ∏ _i : Fin 3, ENNReal.ofReal (2 * (1 + A ^ 2)) := by
        refine Finset.prod_le_prod fun i _ ↦ ENNReal.ofReal_le_ofReal ?_
        have := sq_le_sq' (by linarith [neg_abs_le (y i), hA i]) ((le_abs_self _).trans (hA i))
        linarith
    _ = _ := by simp

private theorem ww_neg (x : V) : ww (-x) = ww x := by simp [ww, om]

private theorem Hw_neg_le : ∃ C : ℝ≥0, ∀ x : V, ENNReal.ofReal (Hw x) ≤ C * ww x ^ 5 := by
  obtain ⟨C, hC, hb⟩ := bump_spec.2.2.2.2.2.2.1
  refine ⟨(C ^ 2).toNNReal ^ 3, fun x ↦ ?_⟩
  have h1 : ∀ t : ℝ, ENNReal.ofReal (‖bh t‖ ^ 2) ≤ (C ^ 2).toNNReal * om t ^ 5 := by
    intro t
    change _ ≤ ENNReal.ofReal (C ^ 2) * om t ^ 5
    rw [om, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
    calc ‖bh t‖ ^ 2 ≤ (C / (1 + t ^ 2) ^ 4) ^ 2 := by gcongr; exact hb t
      _ = C ^ 2 * ((1 + t ^ 2) ^ 8)⁻¹ := by field_simp
      _ ≤ C ^ 2 * ((1 + t ^ 2) ^ 5)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by positivity)
        exact pow_le_pow_right₀ h1 (by norm_num)
      _ = C ^ 2 * (1 / (1 + t ^ 2)) ^ 5 := by field_simp
  rw [Hw, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
  refine (Finset.prod_le_prod fun i _ ↦ h1 (x i)).trans (le_of_eq ?_)
  simp [Finset.prod_mul_distrib, ww, Finset.prod_pow]

private theorem ww_pow_le (x : V) (n : ℕ) : ww x ^ (n + 1) ≤ ww x := by
  rw [pow_succ]
  exact mul_le_of_le_one_left' (pow_le_one' (ww_le_one x) n)

private theorem volume_ball (z : V) {L : ℝ} (hL : 0 < L) :
    volume (Metric.closedBall z L) = ENNReal.ofReal (2 * L) ^ 3 := by
  rw [Real.volume_pi_closedBall _ hL.le]
  simp [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * L)]

private theorem ww_le_average {L : ℝ} (hL : 0 < L) (x : V) :
    ENNReal.ofReal L ^ 3 * ww (L⁻¹ • x) ≤
      8 * ∫⁻ z, ww (L⁻¹ • z) * ENNReal.ofReal (Hw (L⁻¹ • (x - z))) := by
  have h : ∀ z ∈ Metric.closedBall x L, ww (L⁻¹ • x) * (64 : ℝ≥0∞)⁻¹ ≤
      ww (L⁻¹ • z) * ENNReal.ofReal (Hw (L⁻¹ • (x - z))) := by
    intro z hz
    have hz' : ∀ i, |(L⁻¹ • (z - x)) i| ≤ 1 := by
      intro i
      have h1 := (norm_le_pi_norm (z - x) i).trans (by simpa [dist_eq_norm] using hz)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hL), inv_mul_le_one₀ hL]
      simpa using h1
    have h1 := ww_shift (L⁻¹ • x) (L⁻¹ • (z - x))
    rw [← smul_add, add_sub_cancel] at h1
    have h2 := pw_le hz'
    norm_num at h2
    have h3 : 1 ≤ ENNReal.ofReal (Hw (L⁻¹ • (x - z))) := by
      rw [ENNReal.one_le_ofReal]
      refine one_le_Hw fun i ↦ ?_
      have := hz' i
      rwa [← neg_sub x z, smul_neg, Pi.neg_apply, abs_neg] at this
    calc ww (L⁻¹ • x) * (64 : ℝ≥0∞)⁻¹ ≤ (64 * ww (L⁻¹ • z)) * 64⁻¹ := by
          gcongr
          exact h1.trans (by gcongr)
      _ = ww (L⁻¹ • z) := by
          rw [mul_comm (64 : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
            mul_one]
      _ ≤ _ := le_mul_of_one_le_right' h3
  have h4 := setLIntegral_mono' (μ := volume) (Metric.isClosed_closedBall.measurableSet) h
  rw [setLIntegral_const, volume_ball x hL] at h4
  have h5 := h4.trans (setLIntegral_le_lintegral _ _)
  calc ENNReal.ofReal L ^ 3 * ww (L⁻¹ • x) =
      8 * (ww (L⁻¹ • x) * (64 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * L) ^ 3) := by
        rw [ENNReal.ofReal_mul zero_le_two, mul_pow, ENNReal.ofReal_ofNat]
        have : (8 : ℝ≥0∞) * 2 ^ 3 * 64⁻¹ = 1 := by
          rw [show (8 : ℝ≥0∞) * 2 ^ 3 = 64 by norm_num, ENNReal.mul_inv_cancel (by norm_num)
            (by norm_num)]
        calc _ = (8 * 2 ^ 3 * (64 : ℝ≥0∞)⁻¹) * (ENNReal.ofReal L ^ 3 * ww (L⁻¹ • x)) := by
              rw [this, one_mul]
          _ = _ := by ring
    _ ≤ _ := by gcongr

private theorem average_le_ww : ∃ C : ℝ≥0, ∀ (L : ℝ) (_ : 0 < L) (x : V),
    ∫⁻ z, ww (L⁻¹ • z) * ENNReal.ofReal (Hw (L⁻¹ • (x - z))) ≤
      C * ENNReal.ofReal L ^ 3 * ww (L⁻¹ • x) := by
  obtain ⟨C, hC⟩ := Hw_neg_le
  refine ⟨C * (6 * Real.pi).toNNReal ^ 3, fun L hL x ↦ ?_⟩
  calc ∫⁻ z, ww (L⁻¹ • z) * ENNReal.ofReal (Hw (L⁻¹ • (x - z)))
      ≤ ∫⁻ z, C * (ww (L⁻¹ • z) * ww (L⁻¹ • (x - z))) := by
        refine lintegral_mono fun z ↦ ?_
        calc _ ≤ ww (L⁻¹ • z) * (C * ww (L⁻¹ • (x - z))) := by
              gcongr
              exact (hC _).trans (by gcongr; exact ww_pow_le _ 4)
          _ = _ := by ring
    _ ≤ C * (ENNReal.ofReal (6 * Real.pi * L) ^ 3 * ww (L⁻¹ • x)) := by
        rw [lintegral_const_mul _ (by fun_prop)]
        gcongr
        exact ww_conv hL le_rfl x
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        push_cast
        change _ = (C : ℝ≥0∞) * ENNReal.ofReal (6 * Real.pi) ^ 3 * _ * _
        ring

private theorem lintegral_shift (F : V → ℝ≥0∞) (z : V) : ∫⁻ x, F x = ∫⁻ x, F (x + z) :=
  (lintegral_add_right_eq_self F z).symm

private theorem weight_swap {G : V → ℂ} (hG : Measurable G) (L : ℝ) :
    ∫⁻ z, ww (L⁻¹ • z) * ∫⁻ x, ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Hw (L⁻¹ • (x - z))) =
      ∫⁻ x, ‖G x‖ₑ ^ 2 * ∫⁻ z, ww (L⁻¹ • z) * ENNReal.ofReal (Hw (L⁻¹ • (x - z))) := by
  have e1 : ∀ z, ww (L⁻¹ • z) * ∫⁻ x, ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Hw (L⁻¹ • (x - z))) =
      ∫⁻ x, ww (L⁻¹ • z) * (‖G x‖ₑ ^ 2 * ENNReal.ofReal (Hw (L⁻¹ • (x - z)))) := fun z ↦
    (lintegral_const_mul' _ _ (ww_ne_top _)).symm
  have e2 : ∀ x, ‖G x‖ₑ ^ 2 * ∫⁻ z, ww (L⁻¹ • z) * ENNReal.ofReal (Hw (L⁻¹ • (x - z))) =
      ∫⁻ z, ‖G x‖ₑ ^ 2 * (ww (L⁻¹ • z) * ENNReal.ofReal (Hw (L⁻¹ • (x - z)))) := fun x ↦
    (lintegral_const_mul' _ _ (by simp)).symm
  simp only [e1, e2]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
  refine lintegral_congr fun x ↦ lintegral_congr fun z ↦ ?_
  ring

private theorem orth_sum_Hw_at {X ι : Type} [MeasurableSpace X] (s : Finset ι) (near : ι → ι → Prop)
    [DecidableRel near] (M : ℕ) (hs : ∀ i j, near i j → near j i)
    (hM : ∀ i ∈ s, (s.filter (near i)).card ≤ M) {μ : Measure X} [SFinite μ] {Φ : X → V}
    (hΦ : Measurable Φ) {f : ι → X → ℂ} (hf : ∀ i, Integrable (f i) μ) {L : ℝ} (hL : 0 < L)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, ¬ near i j → ∀ ξ η, f i ξ ≠ 0 → f j η ≠ 0 →
      ∃ k, L⁻¹ ≤ |Φ ξ k - Φ η k|) (z : V) :
    ∫⁻ x, ‖∑ i ∈ s, Ext μ Φ (f i) x‖ₑ ^ 2 * ENNReal.ofReal (Hw (L⁻¹ • (x - z))) ≤
      M * ∑ i ∈ s, ∫⁻ x, ‖Ext μ Φ (f i) x‖ₑ ^ 2 * ENNReal.ofReal (Hw (L⁻¹ • (x - z))) := by
  have h := orth_sum_Hw s near M hs hM hΦ (f := fun i ↦ modu Φ z (f i))
    (fun i ↦ integrable_modu hΦ z (hf i)) hL (fun i hi j hj hij ξ η h1 h2 ↦
      hsep i hi j hj hij ξ η (fun h ↦ h1 ((modu_eq_zero Φ z _ ξ).2 h))
        (fun h ↦ h2 ((modu_eq_zero Φ z _ η).2 h)))
  simp only [Ext_modu] at h
  have e : ∀ G : V → ℂ, ∫⁻ x, ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Hw (L⁻¹ • (x - z))) =
      ∫⁻ x, ‖G (x + z)‖ₑ ^ 2 * ENNReal.ofReal (Hw (L⁻¹ • x)) := by
    intro G
    rw [lintegral_shift _ z]
    simp only [add_sub_cancel_right]
  rw [e fun x ↦ ∑ i ∈ s, Ext μ Φ (f i) x]
  simp only [e]
  exact h

private theorem orth_sum : ∃ C : ℝ≥0, ∀ {X ι : Type} [MeasurableSpace X] (s : Finset ι)
    (near : ι → ι → Prop) [DecidableRel near] (M : ℕ) (_ : ∀ i j, near i j → near j i)
    (_ : ∀ i ∈ s, (s.filter (near i)).card ≤ M)
    (μ : Measure X) [SFinite μ] (Φ : X → V) (_ : Measurable Φ) (f : ι → X → ℂ)
    (_ : ∀ i, Integrable (f i) μ) (L : ℝ) (_ : 0 < L)
    (_ : ∀ i ∈ s, ∀ j ∈ s, ¬ near i j → ∀ ξ η, f i ξ ≠ 0 → f j η ≠ 0 →
      ∃ k, L⁻¹ ≤ |Φ ξ k - Φ η k|),
    ∫⁻ x, ‖∑ i ∈ s, Ext μ Φ (f i) x‖ₑ ^ 2 * ww (L⁻¹ • x) ≤
      C * M * ∑ i ∈ s, ∫⁻ x, ‖Ext μ Φ (f i) x‖ₑ ^ 2 * ww (L⁻¹ • x) := by
  obtain ⟨C, hC⟩ := average_le_ww
  refine ⟨8 * C, fun s near _ M hs hM μ _ Φ hΦ f hf L hL hsep ↦ ?_⟩
  have hFm : ∀ i, Measurable (Ext μ Φ (f i)) := fun i ↦ (continuous_Ext hΦ (hf i)).measurable
  have hL3 : ENNReal.ofReal L ^ 3 ≠ 0 := by simp [hL]
  have hL3' : ENNReal.ofReal L ^ 3 ≠ ⊤ := by simp
  have key := orth_sum_Hw_at s near M hs hM hΦ hf hL hsep
  set S : V → ℂ := fun x ↦ ∑ i ∈ s, Ext μ Φ (f i) x with hSdef
  have hS : Measurable S := by fun_prop
  have hin : ∀ G : V → ℂ, Measurable G → Measurable fun z ↦ ∫⁻ x, ‖G x‖ₑ ^ 2 *
      ENNReal.ofReal (Hw (L⁻¹ • (x - z))) := fun G hG ↦
    Measurable.lintegral_prod_right' (f := fun p : V × V ↦
      ‖G p.2‖ₑ ^ 2 * ENNReal.ofReal (Hw (L⁻¹ • (p.2 - p.1)))) (by fun_prop)
  have s1 : ENNReal.ofReal L ^ 3 * ∫⁻ x, ‖S x‖ₑ ^ 2 * ww (L⁻¹ • x) ≤
      8 * ∫⁻ z, ww (L⁻¹ • z) * ∫⁻ x, ‖S x‖ₑ ^ 2 * ENNReal.ofReal (Hw (L⁻¹ • (x - z))) := by
    rw [weight_swap hS, ← lintegral_const_mul _ (by fun_prop),
      ← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun x ↦ ?_
    calc _ = ‖S x‖ₑ ^ 2 * (ENNReal.ofReal L ^ 3 * ww (L⁻¹ • x)) := by ring
      _ ≤ ‖S x‖ₑ ^ 2 * (8 * ∫⁻ z, ww (L⁻¹ • z) * ENNReal.ofReal (Hw (L⁻¹ • (x - z)))) := by
          exact mul_le_mul_right (ww_le_average hL x) _
      _ = _ := by ring
  have s2 : ∫⁻ z, ww (L⁻¹ • z) * ∫⁻ x, ‖S x‖ₑ ^ 2 * ENNReal.ofReal (Hw (L⁻¹ • (x - z))) ≤
      M * ∑ i ∈ s, ∫⁻ z, ww (L⁻¹ • z) *
        ∫⁻ x, ‖Ext μ Φ (f i) x‖ₑ ^ 2 * ENNReal.ofReal (Hw (L⁻¹ • (x - z))) := by
    rw [← lintegral_finsetSum s (f := fun i z ↦ ww (L⁻¹ • z) *
        ∫⁻ x, ‖Ext μ Φ (f i) x‖ₑ ^ 2 * ENNReal.ofReal (Hw (L⁻¹ • (x - z))))
        fun i _ ↦ Measurable.mul (by fun_prop) (hin _ (hFm i)),
      ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top M)]
    refine lintegral_mono fun z ↦ ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_right (key z) _).trans (le_of_eq (by ring))
  have s3 : ∀ i, ∫⁻ z, ww (L⁻¹ • z) *
        ∫⁻ x, ‖Ext μ Φ (f i) x‖ₑ ^ 2 * ENNReal.ofReal (Hw (L⁻¹ • (x - z))) ≤
      C * ENNReal.ofReal L ^ 3 * ∫⁻ x, ‖Ext μ Φ (f i) x‖ₑ ^ 2 * ww (L⁻¹ • x) := by
    intro i
    have := hFm i
    rw [weight_swap (hFm i), ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun x ↦ ?_
    exact (mul_le_mul_right (hC L hL x) _).trans (le_of_eq (by ring))
  refine (ENNReal.mul_le_mul_iff_right hL3 hL3').1 ?_
  refine s1.trans ((mul_le_mul_right (s2.trans (mul_le_mul_right
    (Finset.sum_le_sum fun i _ ↦ s3 i) _)) _).trans (le_of_eq ?_))
  rw [← Finset.mul_sum, ENNReal.coe_mul, ENNReal.coe_ofNat]
  ring

/-- Almost orthogonality with the weight centred at an arbitrary point. -/
private theorem orth_sum_at : ∃ C : ℝ≥0, ∀ {X ι : Type} [MeasurableSpace X] (s : Finset ι)
    (near : ι → ι → Prop) [DecidableRel near] (M : ℕ) (_ : ∀ i j, near i j → near j i)
    (_ : ∀ i ∈ s, (s.filter (near i)).card ≤ M)
    (μ : Measure X) [SFinite μ] (Φ : X → V) (_ : Measurable Φ) (f : ι → X → ℂ)
    (_ : ∀ i, Integrable (f i) μ) (L : ℝ) (_ : 0 < L)
    (_ : ∀ i ∈ s, ∀ j ∈ s, ¬ near i j → ∀ ξ η, f i ξ ≠ 0 → f j η ≠ 0 →
      ∃ k, L⁻¹ ≤ |Φ ξ k - Φ η k|) (a : V),
    ∫⁻ x, ‖∑ i ∈ s, Ext μ Φ (f i) x‖ₑ ^ 2 * ww (L⁻¹ • (x - a)) ≤
      C * M * ∑ i ∈ s, ∫⁻ x, ‖Ext μ Φ (f i) x‖ₑ ^ 2 * ww (L⁻¹ • (x - a)) := by
  obtain ⟨C, hC⟩ := orth_sum
  refine ⟨C, fun s near _ M hs hM μ _ Φ hΦ f hf L hL hsep a ↦ ?_⟩
  have h := hC s near M hs hM μ Φ hΦ (fun i ↦ modu Φ a (f i))
    (fun i ↦ integrable_modu hΦ a (hf i)) L hL (fun i hi j hj hij ξ η h1 h2 ↦
      hsep i hi j hj hij ξ η (fun h ↦ h1 ((modu_eq_zero Φ a _ ξ).2 h))
        (fun h ↦ h2 ((modu_eq_zero Φ a _ η).2 h)))
  simp only [Ext_modu] at h
  have e : ∀ G : V → ℂ, ∫⁻ x, ‖G x‖ₑ ^ 2 * ww (L⁻¹ • (x - a)) =
      ∫⁻ x, ‖G (x + a)‖ₑ ^ 2 * ww (L⁻¹ • x) := by
    intro G
    rw [lintegral_shift _ a]
    simp only [add_sub_cancel_right]
  rw [e fun x ↦ ∑ i ∈ s, Ext μ Φ (f i) x]
  simp only [e]
  exact h

/-! ### Cells and pieces -/

/-- The half-open unit square. -/
private def Q0 : Set P := {ξ | ∀ i, 0 ≤ ξ i ∧ ξ i < 1}

/-- For positive `n`, the index of the cell of side `1 / n` containing a frequency. -/
private def cell (n : ℕ) (ξ : P) : Fin 2 → ℤ := fun i ↦ ⌊(n : ℝ) * ξ i⌋

/-- For positive `n`, the cells of side `1 / n` which meet the unit square. -/
private def grid (n : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ ↦ Finset.Ico 0 (n : ℤ)

/-- The restriction of a density to a cell. -/
private def pc (n : ℕ) (m : Fin 2 → ℤ) (f : P → ℂ) (ξ : P) : ℂ := if cell n ξ = m then f ξ else 0

/-- Bounded measurable densities supported in the unit square. -/
private structure Adm (f : P → ℂ) : Prop where
  meas : Measurable f
  bdd : ∃ B : ℝ, ∀ ξ, ‖f ξ‖ ≤ B
  supp : ∀ ξ, ξ ∉ Q0 → f ξ = 0

private theorem Q0_eq : Q0 = Set.pi univ fun _ ↦ Ico (0 : ℝ) 1 := by
  ext ξ
  simp [Q0]

private theorem measurableSet_Q0 : MeasurableSet Q0 := by
  rw [Q0_eq]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private theorem volume_Q0 : volume Q0 = 1 := by
  rw [Q0_eq, volume_pi_pi]
  simp

private theorem measurable_cell (n : ℕ) : Measurable (cell n) :=
  measurable_pi_iff.2 fun i ↦ Int.measurable_floor.comp
    (measurable_const.mul (measurable_pi_apply i))

private theorem measurableSet_cell (n : ℕ) (m : Fin 2 → ℤ) : MeasurableSet {ξ | cell n ξ = m} :=
  measurable_cell n (measurableSet_singleton m)

private theorem pc_ne_zero {n : ℕ} {m : Fin 2 → ℤ} {f : P → ℂ} {ξ : P} (h : pc n m f ξ ≠ 0) :
    cell n ξ = m ∧ f ξ ≠ 0 := by
  unfold pc at h
  split_ifs at h with h1
  · exact ⟨h1, h⟩
  · exact absurd rfl h

private theorem norm_pc_le (n : ℕ) (m : Fin 2 → ℤ) (f : P → ℂ) (ξ : P) : ‖pc n m f ξ‖ ≤ ‖f ξ‖ := by
  unfold pc
  split_ifs <;> simp

private theorem Adm.mem {f : P → ℂ} (hf : Adm f) {ξ : P} (h : f ξ ≠ 0) : ξ ∈ Q0 := by
  by_contra h'
  exact h (hf.supp ξ h')

private theorem Adm.pc {f : P → ℂ} (hf : Adm f) (n : ℕ) (m : Fin 2 → ℤ) : Adm (pc n m f) := by
  refine ⟨Measurable.ite (measurableSet_cell n m) hf.meas measurable_const, ?_, fun ξ h ↦ ?_⟩
  · obtain ⟨B, hB⟩ := hf.bdd
    exact ⟨B, fun ξ ↦ (norm_pc_le n m f ξ).trans (hB ξ)⟩
  · by_contra h'
    exact (pc_ne_zero h').2 (hf.supp ξ h)

private theorem Adm.integrable {f : P → ℂ} (hf : Adm f) : Integrable f := by
  obtain ⟨B, hB⟩ := hf.bdd
  have h1 : IntegrableOn f Q0 := by
    refine Measure.integrableOn_of_bounded (M := B) ?_ hf.meas.aestronglyMeasurable
      (ae_of_all _ hB)
    simp [volume_Q0]
  refine (integrableOn_iff_integrable_of_support_subset fun ξ hξ ↦ ?_).1 h1
  exact hf.mem hξ

private theorem Adm.modu {f : P → ℂ} (hf : Adm f) {Φ : P → V} (hΦ : Measurable Φ) (z : V) :
    Adm (modu Φ z f) := by
  refine ⟨measurable_modu hΦ z hf.meas, ?_, fun ξ h ↦ ?_⟩
  · obtain ⟨B, hB⟩ := hf.bdd
    exact ⟨B, fun ξ ↦ (norm_modu Φ z f ξ).le.trans (hB ξ)⟩
  · exact (modu_eq_zero Φ z f ξ).2 (hf.supp ξ h)

private theorem cell_mem_grid {n : ℕ} (hn : 0 < n) {ξ : P} (h : ξ ∈ Q0) : cell n ξ ∈ grid n := by
  rw [grid, Fintype.mem_piFinset]
  intro i
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Finset.mem_Ico, cell]
  refine ⟨Int.floor_nonneg.2 (mul_nonneg hn'.le (h i).1), Int.floor_lt.2 ?_⟩
  push_cast
  nlinarith [(h i).2]

private theorem sum_pc {n : ℕ} (hn : 0 < n) {f : P → ℂ} (hf : ∀ ξ, ξ ∉ Q0 → f ξ = 0) (ξ : P) :
    ∑ m ∈ grid n, pc n m f ξ = f ξ := by
  unfold pc
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (hf ξ fun h' ↦ h (cell_mem_grid hn h')).symm

private theorem cell_close {n : ℕ} (hn : 0 < n) {ξ η : P} (h : cell n ξ = cell n η) (i : Fin 2) :
    |ξ i - η i| ≤ (n : ℝ)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h i)
  rw [← mul_sub, abs_mul, abs_of_pos hn'] at h1
  rw [← one_div, le_div_iff₀ hn', mul_comm]
  exact h1.le

private theorem cell_close_norm {n : ℕ} (hn : 0 < n) {ξ η : P} (h : cell n ξ = cell n η) :
    ‖ξ - η‖ ≤ (n : ℝ)⁻¹ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
    simpa using cell_close hn h i

private theorem cell_far {n : ℕ} (hn : 0 < n) (ξ η : P) (i : Fin 2) :
    (|(cell n ξ i : ℝ) - cell n η i| - 1) * (n : ℝ)⁻¹ ≤ |ξ i - η i| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Int.floor_le ((n : ℝ) * ξ i)
  have h2 := Int.lt_floor_add_one ((n : ℝ) * ξ i)
  have h3 := Int.floor_le ((n : ℝ) * η i)
  have h4 := Int.lt_floor_add_one ((n : ℝ) * η i)
  have e : (n : ℝ) * |ξ i - η i| = |n * ξ i - n * η i| := by
    rw [← mul_sub, abs_mul, abs_of_pos hn']
  rw [← div_eq_mul_inv, div_le_iff₀ hn', mul_comm, e]
  simp only [cell]
  rcases abs_cases ((⌊(n : ℝ) * ξ i⌋ : ℝ) - ⌊(n : ℝ) * η i⌋) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
  rcases abs_cases ((n : ℝ) * ξ i - n * η i) with ⟨h6, _⟩ | ⟨h6, _⟩ <;> linarith

private theorem cell_refine (r N : ℕ) (hN : 0 < N) (ξ : P) (i : Fin 2) :
    cell r ξ i = cell (r * N) ξ i / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [cell, cell, ← Int.floor_div_natCast]
  congr 1
  push_cast
  field_simp

/-- For positive `N`, the parent of a cell. -/
private def par (N : ℕ) (m : Fin 2 → ℤ) : Fin 2 → ℤ := fun i ↦ m i / N

private theorem pc_pc (r N : ℕ) (hN : 0 < N) (m m' : Fin 2 → ℤ) (f : P → ℂ) :
    pc (r * N) m' (pc r m f) = if par N m' = m then pc (r * N) m' f else 0 := by
  ext ξ
  by_cases h : cell (r * N) ξ = m'
  · have h1 : cell r ξ = par N m' := by
      ext i
      rw [cell_refine r N hN, h, par]
    split_ifs with h2
    · simp [pc, h, h1, h2]
    · simp [pc, h, h1, h2]
  · split_ifs with h2
    · simp [pc, h]
    · simp [pc, h]

/-- Two cells are near when their indices differ by at most `A`. -/
private def nearc (A : ℕ) (m m' : Fin 2 → ℤ) : Prop := ∀ i, |m i - m' i| ≤ (A : ℤ)

private instance (A : ℕ) : DecidableRel (nearc A) := fun _ _ ↦ Fintype.decidableForallFintype

private theorem nearc_symm {A : ℕ} (m m' : Fin 2 → ℤ) (h : nearc A m m') :
    nearc A m' m := fun i ↦ by
  rw [abs_sub_comm]
  exact h i

private theorem card_nearc (A : ℕ) (s : Finset (Fin 2 → ℤ)) (m : Fin 2 → ℤ) :
    (s.filter (nearc A m)).card ≤ (2 * A + 1) ^ 2 := by
  have h : s.filter (nearc A m) ⊆
      Fintype.piFinset fun i ↦ Finset.Icc (m i - A) (m i + A) := by
    intro m' hm'
    rw [Finset.mem_filter] at hm'
    rw [Fintype.mem_piFinset]
    intro i
    have := abs_le.1 (hm'.2 i)
    rw [Finset.mem_Icc]
    omega
  refine (Finset.card_le_card h).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  have : ∀ i, (Finset.Icc (m i - A) (m i + A)).card = 2 * A + 1 := by
    intro i
    rw [Int.card_Icc]
    omega
  simp [this]

private theorem sum_lintegral_pc {n : ℕ} (hn : 0 < n) {f : P → ℂ} (hf : Adm f) {G : ℂ → ℝ≥0∞}
    (hG : Measurable G) (hG0 : G 0 = 0) :
    ∑ m ∈ grid n, ∫⁻ ξ, G (pc n m f ξ) = ∫⁻ ξ, G (f ξ) := by
  rw [← lintegral_finsetSum (grid n) (f := fun m ξ ↦ G (pc n m f ξ))
    fun m _ ↦ hG.comp (hf.pc n m).meas]
  refine lintegral_congr fun ξ ↦ ?_
  have : ∀ m, G (pc n m f ξ) = if cell n ξ = m then G (f ξ) else 0 := by
    intro m
    unfold pc
    split_ifs <;> simp [hG0]
  simp only [this]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [hf.supp ξ fun h' ↦ h (cell_mem_grid hn h'), hG0]

private theorem volume_cell_le {n : ℕ} (hn : 0 < n) (m : Fin 2 → ℤ) :
    volume {ξ | cell n ξ = m} ≤ ENNReal.ofReal (n : ℝ)⁻¹ ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : {ξ | cell n ξ = m} ⊆ Set.pi univ fun i ↦ Ico ((m i : ℝ) * (n : ℝ)⁻¹)
      ((m i : ℝ) * (n : ℝ)⁻¹ + (n : ℝ)⁻¹) := by
    intro ξ hξ i _
    have h1 := Int.floor_le ((n : ℝ) * ξ i)
    have h2 := Int.lt_floor_add_one ((n : ℝ) * ξ i)
    have h3 : ⌊(n : ℝ) * ξ i⌋ = m i := congrFun hξ i
    rw [h3] at h1 h2
    constructor
    · rw [← div_eq_mul_inv, div_le_iff₀ hn']
      linarith
    · rw [← add_one_mul, ← div_eq_mul_inv, lt_div_iff₀ hn']
      linarith
  refine (measure_mono h).trans ?_
  rw [volume_pi_pi]
  simp

private theorem sq_lintegral_pc_le {n : ℕ} (hn : 0 < n) (m : Fin 2 → ℤ) {f : P → ℂ} (hf : Adm f) :
    (∫⁻ ξ, ‖pc n m f ξ‖ₑ) ^ 2 ≤ ENNReal.ofReal (n : ℝ)⁻¹ ^ 2 * ∫⁻ ξ, ‖pc n m f ξ‖ₑ ^ 2 := by
  have hS := measurableSet_cell n m
  have e : ∀ q : ℕ, q ≠ 0 → ∫⁻ ξ, ‖pc n m f ξ‖ₑ ^ q =
      ∫⁻ ξ in {ξ | cell n ξ = m}, 1 * ‖f ξ‖ₑ ^ q := by
    intro q hq
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun ξ ↦ ?_
    by_cases h : cell n ξ = m
    · rw [indicator_of_mem (by exact h)]
      simp [pc, h]
    · rw [indicator_of_notMem (by exact h)]
      simp [pc, h, hq]
  have h1 := e 1 one_ne_zero
  simp only [pow_one] at h1
  rw [h1, e 2 two_ne_zero]
  refine (jensen_sq measurable_const hf.meas.eNorm).trans ?_
  gcongr
  rw [setLIntegral_const, one_mul]
  exact volume_cell_le hn m

private theorem Adm.lintegral_lt_top {f : P → ℂ} (hf : Adm f) : ∫⁻ ξ, ‖f ξ‖ₑ < ⊤ :=
  hf.integrable.2

/-! ### The multiscale energies -/

/-- The energy of a density at scale `n`, localised near `a`. -/
private def En (Ψ : P → V) (f : P → ℂ) (n : ℕ) (a : V) : ℝ≥0∞ :=
  ∑ m ∈ grid n, ∫⁻ t, ‖Ext volume Ψ (pc n m f) t‖ₑ ^ 2 * ww ((n : ℝ)⁻¹ • (t - a))

private theorem measurable_Ext_pc {Ψ : P → V} (hΨ : Measurable Ψ) {f : P → ℂ} (hf : Adm f) (n : ℕ)
    (m : Fin 2 → ℤ) : Measurable (Ext volume Ψ (pc n m f)) :=
  (continuous_Ext hΨ (hf.pc n m).integrable).measurable

private theorem measurable_En {Ψ : P → V} (hΨ : Measurable Ψ) {f : P → ℂ} (hf : Adm f) (n : ℕ) :
    Measurable (En Ψ f n) := by
  refine Finset.measurable_sum _ fun m _ ↦ ?_
  have := measurable_Ext_pc hΨ hf n m
  exact Measurable.lintegral_prod_right' (f := fun p : V × V ↦
    ‖Ext volume Ψ (pc n m f) p.2‖ₑ ^ 2 * ww ((n : ℝ)⁻¹ • (p.2 - p.1))) (by fun_prop)

private theorem measurable_piece_line {F : V → ℂ} (hF : Measurable F) (j : Fin 3) (c L : ℝ) (b : V)
    :
    Measurable fun τ : ℝ ↦ om (L⁻¹ * τ) *
      ∫⁻ t, ‖F t‖ₑ ^ 2 * ww (c • (t - (b + sg j τ))) := by
  exact Measurable.mul (by fun_prop) (Measurable.lintegral_prod_right' (f := fun p : ℝ × V ↦
    ‖F p.2‖ₑ ^ 2 * ww (c • (p.2 - (b + sg j p.1)))) (by fun_prop))

private theorem piece_line {F : V → ℂ} (hF : Measurable F) (j : Fin 3) (c L : ℝ) (b : V) {K : ℝ≥0∞}
    (hK : K ≠ ⊤)
    (h : ∀ t, ‖F t‖ₑ ^ 2 ≤ K * ∫⁻ τ, om (L⁻¹ * τ) * ‖F (t + sg j τ)‖ₑ ^ 2) :
    ∫⁻ t, ‖F t‖ₑ ^ 2 * ww (c • (t - b)) ≤ K * ∫⁻ τ, om (L⁻¹ * τ) *
      ∫⁻ t, ‖F t‖ₑ ^ 2 * ww (c • (t - (b + sg j τ))) := by
  have e : ∀ τ : ℝ, ∫⁻ t, ‖F t‖ₑ ^ 2 * ww (c • (t - (b + sg j τ))) =
      ∫⁻ t, ‖F (t + sg j τ)‖ₑ ^ 2 * ww (c • (t - b)) := by
    intro τ
    rw [lintegral_shift _ (sg j τ)]
    simp only [add_sub_add_right_eq_sub]
  have e2 : ∀ τ : ℝ, om (L⁻¹ * τ) *
      ∫⁻ t, ‖F t‖ₑ ^ 2 * ww (c • (t - (b + sg j τ))) =
      ∫⁻ t, om (L⁻¹ * τ) * ‖F (t + sg j τ)‖ₑ ^ 2 * ww (c • (t - b)) := by
    intro τ
    rw [e, ← lintegral_const_mul' _ _ (om_ne_top _)]
    exact lintegral_congr fun t ↦ by ring
  simp only [e2]
  have hm : Measurable fun p : ℝ × V ↦
      om (L⁻¹ * p.1) * ‖F (p.2 + sg j p.1)‖ₑ ^ 2 * ww (c • (p.2 - b)) := by fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul' _ _ hK]
  refine lintegral_mono fun t ↦ ?_
  rw [lintegral_mul_const' _ _ (ww_ne_top _), ← mul_assoc]
  exact mul_le_mul_left (h t) _

/-- The energy is almost constant in a direction in which the phase hardly varies. -/
private theorem En_line : ∃ C : ℝ≥0, ∀ (Ψ : P → V) (_ : Measurable Ψ) (f : P → ℂ) (_ : Adm f)
    (n : ℕ) (_ : 0 < n) (j : Fin 3) (L : ℝ) (_ : 0 < L)
    (_ : ∀ ξ η, f ξ ≠ 0 → f η ≠ 0 → cell n ξ = cell n η → |Ψ ξ j - Ψ η j| ≤ L⁻¹) (b : V),
    En Ψ f n b ≤ C * ENNReal.ofReal L⁻¹ *
      ∫⁻ τ, om (L⁻¹ * τ) * En Ψ f n (b + sg j τ) := by
  obtain ⟨C, hC⟩ := exists_local_line
  refine ⟨C, fun Ψ hΨ f hf n hn j L hL hv b ↦ ?_⟩
  have key : ∀ m ∈ grid n, ∫⁻ t, ‖Ext volume Ψ (pc n m f) t‖ₑ ^ 2 * ww ((n : ℝ)⁻¹ • (t - b)) ≤
      C * ENNReal.ofReal L⁻¹ * ∫⁻ τ, om (L⁻¹ * τ) *
        ∫⁻ t, ‖Ext volume Ψ (pc n m f) t‖ₑ ^ 2 *
          ww ((n : ℝ)⁻¹ • (t - (b + sg j τ))) := by
    intro m _
    have hθ : ∃ θ, ∀ ξ, pc n m f ξ ≠ 0 → |Ψ ξ j - θ| ≤ L⁻¹ := by
      by_cases h : ∃ ξ, pc n m f ξ ≠ 0
      · obtain ⟨η, hη⟩ := h
        refine ⟨Ψ η j, fun ξ hξ ↦ hv ξ η (pc_ne_zero hξ).2 (pc_ne_zero hη).2 ?_⟩
        rw [(pc_ne_zero hξ).1, (pc_ne_zero hη).1]
      · push Not at h
        exact ⟨0, fun ξ hξ ↦ absurd (h ξ) hξ⟩
    obtain ⟨θ, hθ⟩ := hθ
    exact piece_line (measurable_Ext_pc hΨ hf n m) j _ L b
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (hC volume Ψ (pc n m f) hΨ (hf.pc n m).integrable j L θ hL hθ)
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← lintegral_finsetSum (grid n) (f := fun m τ ↦ om (L⁻¹ * τ) *
      ∫⁻ t, ‖Ext volume Ψ (pc n m f) t‖ₑ ^ 2 * ww ((n : ℝ)⁻¹ • (t - (b + sg j τ))))
    fun m _ ↦ measurable_piece_line (measurable_Ext_pc hΨ hf n m) j _ L b]
  congr 1
  refine lintegral_congr fun τ ↦ ?_
  rw [← Finset.mul_sum, En]

/-- Averaging the energy at scale `n` against the weight at a larger scale. -/
private theorem En_average : ∀ (Ψ : P → V) (_ : Measurable Ψ) (f : P → ℂ) (_ : Adm f)
    (n : ℕ) (_ : 0 < n) (L : ℝ) (_ : (n : ℝ) ≤ L) (a : V),
    ∫⁻ x, ww (L⁻¹ • x) * En Ψ f n (a + x) ≤ ENNReal.ofReal (6 * Real.pi * n) ^ 3 *
      ∑ m ∈ grid n, ∫⁻ t, ‖Ext volume Ψ (pc n m f) t‖ₑ ^ 2 * ww (L⁻¹ • (t - a)) := by
  intro Ψ hΨ f hf n hn L hL a
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∀ x, ww (L⁻¹ • x) * En Ψ f n (a + x) = ∑ m ∈ grid n, ∫⁻ t, ww (L⁻¹ • x) *
      (‖Ext volume Ψ (pc n m f) t‖ₑ ^ 2 * ww ((n : ℝ)⁻¹ • (t - (a + x)))) := by
    intro x
    rw [En, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ (lintegral_const_mul' _ _ (ww_ne_top _)).symm
  simp only [e]
  rw [lintegral_finsetSum _ fun m _ ↦ ?_, Finset.mul_sum]
  · refine Finset.sum_le_sum fun m _ ↦ ?_
    set F := Ext volume Ψ (pc n m f) with hF
    have hFm : Measurable F := measurable_Ext_pc hΨ hf n m
    rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop)),
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun t ↦ ?_
    have h1 := ww_conv hn' hL (t - a)
    rw [← lintegral_sub_swap _ (t - a)] at h1
    simp only [sub_sub_cancel] at h1
    calc ∫⁻ x, ww (L⁻¹ • x) * (‖F t‖ₑ ^ 2 * ww ((n : ℝ)⁻¹ • (t - (a + x))))
        = ‖F t‖ₑ ^ 2 * ∫⁻ x, ww ((n : ℝ)⁻¹ • (t - a - x)) * ww (L⁻¹ • x) := by
          rw [← lintegral_const_mul' _ _ (by simp)]
          refine lintegral_congr fun x ↦ ?_
          rw [sub_sub]
          ring
      _ ≤ _ := (mul_le_mul_right h1 _).trans (le_of_eq (by ring))
  · have := measurable_Ext_pc hΨ hf n m
    exact Measurable.lintegral_prod_right' (f := fun p : V × V ↦ ww (L⁻¹ • p.1) *
      (‖Ext volume Ψ (pc n m f) p.2‖ₑ ^ 2 * ww ((n : ℝ)⁻¹ • (p.2 - (a + p.1))))) (by fun_prop)

/-- Passing to finer cells by almost orthogonality. -/
private theorem En_refine : ∃ C : ℝ≥0, ∀ (A : ℕ) (Ψ : P → V) (_ : Measurable Ψ) (f : P → ℂ)
    (_ : Adm f)
    (n N : ℕ) (_ : 0 < n) (_ : 0 < N)
    (_ : ∀ ξ η, f ξ ≠ 0 → f η ≠ 0 → ¬ nearc A (cell (n * N) ξ) (cell (n * N) η) →
      ∃ k, ((n * N : ℕ) : ℝ)⁻¹ ≤ |Ψ ξ k - Ψ η k|) (a : V),
    ∑ m ∈ grid n, ∫⁻ t, ‖Ext volume Ψ (pc n m f) t‖ₑ ^ 2 *
        ww (((n * N : ℕ) : ℝ)⁻¹ • (t - a)) ≤
      C * ((2 * A + 1) ^ 2 : ℕ) * En Ψ f (n * N) a := by
  obtain ⟨C, hC⟩ := orth_sum_at
  refine ⟨C, fun A Ψ hΨ f hf n N hn hN hsep a ↦ ?_⟩
  have hL : (0 : ℝ) < ((n * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hN
  have h1 : ∀ m ∈ grid n, ∫⁻ t, ‖Ext volume Ψ (pc n m f) t‖ₑ ^ 2 *
        ww (((n * N : ℕ) : ℝ)⁻¹ • (t - a)) ≤ C * ((2 * A + 1) ^ 2 : ℕ) *
      ∑ m' ∈ grid (n * N), ∫⁻ t, ‖Ext volume Ψ (pc (n * N) m' (pc n m f)) t‖ₑ ^ 2 *
        ww (((n * N : ℕ) : ℝ)⁻¹ • (t - a)) := by
    intro m _
    have h := hC (grid (n * N)) (nearc A) ((2 * A + 1) ^ 2) (fun i j ↦ nearc_symm i j)
      (fun i _ ↦ card_nearc A _ i) volume Ψ hΨ (fun m' ↦ pc (n * N) m' (pc n m f))
      (fun m' ↦ ((hf.pc n m).pc _ m').integrable) _ hL (fun i _ j _ hij ξ η h1 h2 ↦
        hsep ξ η (pc_ne_zero (pc_ne_zero h1).2).2 (pc_ne_zero (pc_ne_zero h2).2).2
          (by rwa [(pc_ne_zero h1).1, (pc_ne_zero h2).1])) a
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun t ↦ ?_
    rw [← Ext_sum _ _ hΨ fun m' _ ↦ ((hf.pc n m).pc _ m').integrable]
    simp only [sum_pc (Nat.mul_pos hn hN) (hf.pc n m).supp]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm, En]
  congr 1
  refine Finset.sum_congr rfl fun m' hm' ↦ ?_
  have hp : par N m' ∈ grid n := by
    rw [grid, Fintype.mem_piFinset] at hm' ⊢
    intro i
    have := Finset.mem_Ico.1 (hm' i)
    rw [Finset.mem_Ico, par]
    refine ⟨Int.ediv_nonneg this.1 (by positivity), Int.ediv_lt_of_lt_mul (by exact_mod_cast hN) ?_⟩
    exact_mod_cast this.2
  have hz : ∀ t, Ext volume Ψ (0 : P → ℂ) t = 0 := fun t ↦ by simp [Ext]
  rw [Finset.sum_eq_single_of_mem _ hp]
  · rw [pc_pc n N hN, ite_eq_left rfl]
  · intro m _ hm
    rw [pc_pc n N hN, ite_eq_right fun h ↦ hm h.symm]
    simp [hz]

/-! ### The trilinear induction on scales -/

/-- Three admissible densities whose phases satisfy coordinate Lipschitz, flatness, and
cell-separation bounds (transversality enters separately where used). -/
private structure TriData (C0 : ℝ) (A N : ℕ) (Ψ : Fin 3 → P → V) (f : Fin 3 → P → ℂ) : Prop where
  meas : ∀ j, Measurable (Ψ j)
  adm : ∀ j, Adm (f j)
  lip : ∀ j ξ η, f j ξ ≠ 0 → f j η ≠ 0 → ∀ k, |Ψ j ξ k - Ψ j η k| ≤ C0 * ‖ξ - η‖
  flat : ∀ j ξ η, f j ξ ≠ 0 → f j η ≠ 0 → |Ψ j ξ j - Ψ j η j| ≤ C0 / N * ‖ξ - η‖
  sep : ∀ j n, 0 < n → ∀ ξ η, f j ξ ≠ 0 → f j η ≠ 0 → ¬ nearc A (cell n ξ) (cell n η) →
    ∃ k, (n : ℝ)⁻¹ ≤ |Ψ j ξ k - Ψ j η k|

/-- The normalised product of energies at scale `n`. -/
private def Gn (Ψ : Fin 3 → P → V) (f : Fin 3 → P → ℂ) (n : ℕ) (a : V) : ℝ≥0∞ :=
  ∏ j, (ENNReal.ofReal (n : ℝ)⁻¹ ^ 3 * En (Ψ j) (f j) n a) ^ (1 / 2 : ℝ)

private theorem prod_half_mul (c : ℝ≥0∞) (u : Fin 3 → ℝ≥0∞) :
    ∏ j, (c * u j) ^ (1 / 2 : ℝ) = c ^ (3 / 2 : ℝ) * ∏ j, u j ^ (1 / 2 : ℝ) := by
  have h32 : c ^ (3 / 2 : ℝ) = c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), Fin.prod_univ_three,
    h32]
  ring

private theorem measurable_Gn {C0 : ℝ} {A N : ℕ} {Ψ : Fin 3 → P → V} {f : Fin 3 → P → ℂ}
    (h : TriData C0 A N Ψ f) (n : ℕ) : Measurable (Gn Ψ f n) := by
  have := fun j ↦ measurable_En (h.meas j) (h.adm j) n
  unfold Gn
  fun_prop

private theorem measurable_update_pair (j : Fin 3) :
    Measurable fun p : V × ℝ ↦ (Function.update p.1 j p.2 : V) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  by_cases h : i = j
  · subst h
    simpa using measurable_snd
  · simp only [Function.update_of_ne h]
    fun_prop

private theorem ofReal_inv_mul {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal x⁻¹ * ENNReal.ofReal x = 1 := by
  rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hx.ne', ENNReal.ofReal_one]

/-- Integrating the line averages over the cube. -/
private theorem lintegral_line_le (j : Fin 3) {L : ℝ} (hL : 0 < L) {E : V → ℝ≥0∞}
    (hE : Measurable E) :
    ∫⁻ s in Icc (0 : V) (fun _ ↦ L), ∫⁻ τ, om (L⁻¹ * τ) * E (Function.update s j τ) ≤
      4 * ENNReal.ofReal L * ∫⁻ x, ww (L⁻¹ • x) * E x := by
  have hS : MeasurableSet (Icc (0 : V) (fun _ ↦ L)) := measurableSet_Icc
  have hup := measurable_update_pair j
  have hH : Measurable fun s : V ↦ ∫⁻ τ, om (L⁻¹ * τ) * E (Function.update s j τ) :=
    Measurable.lintegral_prod_right' (f := fun p : V × ℝ ↦
      om (L⁻¹ * p.2) * E (Function.update p.1 j p.2)) (by fun_prop)
  have hins : Measurable fun p : ℝ × P ↦ (j.insertNth p.1 p.2 : V) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) j).symm.measurable
  have hom : ∀ t ∈ Icc 0 L, (1 : ℝ≥0∞) ≤ 2 * om (L⁻¹ * t) := by
    intro t ht
    rw [om, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, ENNReal.one_le_ofReal,
      mul_one_div, le_div_iff₀ (by positivity), one_mul]
    have h1 : L⁻¹ * t ≤ 1 := by
      rw [inv_mul_le_one₀ hL]
      exact ht.2
    have h2 : 0 ≤ L⁻¹ * t := mul_nonneg (by positivity) ht.1
    nlinarith
  rw [← lintegral_indicator hS, lintegral_insert j (hH.indicator hS),
    lintegral_insert j (by fun_prop)]
  have hww : ∀ τ (y : P), ww (L⁻¹ • (j.insertNth τ y : V)) =
      om (L⁻¹ * τ) * ∏ i, om (L⁻¹ * y i) := by
    intro τ y
    rw [ww, Fin.prod_univ_succAbove _ j]
    simp
  have key : ∀ σ : ℝ, ∫⁻ y : P, (Icc (0 : V) (fun _ ↦ L)).indicator
      (fun s ↦ ∫⁻ τ, om (L⁻¹ * τ) * E (Function.update s j τ)) (j.insertNth σ y) ≤
      (Icc 0 L).indicator (fun _ ↦ 4 * ∫⁻ τ, ∫⁻ y : P, ww (L⁻¹ • (j.insertNth τ y : V)) *
        E (j.insertNth τ y)) σ := by
    intro σ
    by_cases hσ : σ ∈ Icc 0 L
    · rw [indicator_of_mem hσ, lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop)),
        ← lintegral_const_mul' _ _ (by norm_num)]
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : (j.insertNth σ y : V) ∈ Icc (0 : V) (fun _ ↦ L)
      · rw [indicator_of_mem hy, ← lintegral_const_mul' _ _ (by norm_num)]
        refine lintegral_mono fun τ ↦ ?_
        rw [Fin.update_insertNth, hww, ← mul_assoc]
        refine mul_le_mul_left ?_ _
        have h1 : ∀ i, (1 : ℝ≥0∞) ≤ 2 * om (L⁻¹ * y i) := by
          intro i
          refine hom _ ⟨?_, ?_⟩
          · simpa using hy.1 (j.succAbove i)
          · simpa using hy.2 (j.succAbove i)
        calc om (L⁻¹ * τ) = om (L⁻¹ * τ) * (1 * 1) := by simp
          _ ≤ om (L⁻¹ * τ) * ((2 * om (L⁻¹ * y 0)) * (2 * om (L⁻¹ * y 1))) := by
              gcongr
              · exact h1 0
              · exact h1 1
          _ = _ := by
              rw [Fin.prod_univ_two]
              ring
      · rw [indicator_of_notMem hy]
        exact zero_le
    · rw [indicator_of_notMem hσ]
      refine le_of_eq ((lintegral_congr fun y ↦ indicator_of_notMem (fun h ↦ hσ ?_) _).trans
        lintegral_zero)
      exact ⟨by simpa using h.1 j, by simpa using h.2 j⟩
  refine (lintegral_mono key).trans (le_of_eq ?_)
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero]
  ring

/-- The local form of the inductive step. -/
private theorem step_local (C0 : ℝ) (hC0 : 1 ≤ C0) (A : ℕ) : ∃ C : ℝ≥0, ∀ (N : ℕ) (_ : 0 < N)
    (Ψ : Fin 3 → P → V) (f : Fin 3 → P → ℂ) (_ : TriData C0 A N Ψ f) (n : ℕ) (_ : 0 < n) (a : V),
    ∫⁻ s in Icc (0 : V) (fun _ ↦ ((n * N : ℕ) : ℝ)), Gn Ψ f n (a + s) ≤
      C * ENNReal.ofReal ((n * N : ℕ) : ℝ) ^ 3 * Gn Ψ f (n * N) a := by
  obtain ⟨C1, hC1⟩ := En_line
  obtain ⟨C2, hC2⟩ := En_refine
  set K : ℝ≥0 := 4 * C1 * C0.toNNReal * 4 * (6 * Real.pi).toNNReal ^ 3 * C2 *
    ((2 * A + 1) ^ 2 : ℕ) with hK
  refine ⟨K ^ (3 / 2 : ℝ), fun N hN Ψ f h n hn a ↦ ?_⟩
  set L : ℝ := ((n * N : ℕ) : ℝ) with hLdef
  have hL : 0 < L := by
    rw [hLdef]
    exact_mod_cast Nat.mul_pos hn hN
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hLn : (n : ℝ) ≤ L := by
    rw [hLdef]
    exact_mod_cast Nat.le_mul_of_pos_right n hN
  have hC0' : 0 < C0 := by linarith
  have mE := fun j ↦ measurable_En (h.meas j) (h.adm j) n
  let H : Fin 3 → V → ℝ≥0∞ := fun j s ↦
    ∫⁻ τ, om (L⁻¹ * τ) * En (Ψ j) (f j) n (a + Function.update s j τ)
  have hH : ∀ j, Measurable (H j) := by
    intro j
    have := mE j
    have hup := measurable_update_pair j
    exact Measurable.lintegral_prod_right' (f := fun p : V × ℝ ↦
      om (L⁻¹ * p.2) * En (Ψ j) (f j) n (a + Function.update p.1 j p.2)) (by fun_prop)
  set x := ENNReal.ofReal (n : ℝ) with hx
  set y := ENNReal.ofReal L with hy
  have hx1 : ENNReal.ofReal (n : ℝ)⁻¹ * x = 1 := ofReal_inv_mul hn'
  have hy1 : ENNReal.ofReal L⁻¹ * y = 1 := ofReal_inv_mul hL
  set κ : ℝ≥0∞ := ENNReal.ofReal (n : ℝ)⁻¹ ^ 3 * (4 * C1 * C0.toNNReal * ENNReal.ofReal L⁻¹)
    with hκ
  set lam : ℝ≥0∞ := 4 * y * (ENNReal.ofReal (6 * Real.pi * n) ^ 3 *
    (C2 * ((2 * A + 1) ^ 2 : ℕ))) * y ^ 3 with hlam
  -- pointwise domination by line averages
  have p1 : ∀ s ∈ Icc (0 : V) (fun _ ↦ L), ∀ j,
      ENNReal.ofReal (n : ℝ)⁻¹ ^ 3 * En (Ψ j) (f j) n (a + s) ≤ κ * H j s := by
    intro s hs j
    rw [hκ, mul_assoc]
    refine mul_le_mul_right ?_ _
    have hv : ∀ ξ η, f j ξ ≠ 0 → f j η ≠ 0 → cell n ξ = cell n η →
        |Ψ j ξ j - Ψ j η j| ≤ (L / C0)⁻¹ := by
      intro ξ η h1 h2 h3
      refine (h.flat j ξ η h1 h2).trans ?_
      calc C0 / N * ‖ξ - η‖ ≤ C0 / N * (n : ℝ)⁻¹ := by
            gcongr
            exact cell_close_norm hn h3
        _ = (L / C0)⁻¹ := by
            rw [hLdef]
            push_cast
            field_simp
    have h1 := hC1 (Ψ j) (h.meas j) (f j) (h.adm j) n hn j (L / C0) (by positivity) hv (a + s)
    refine h1.trans ?_
    rw [← lintegral_sub_right_eq_self _ (s j)]
    have e1 : ENNReal.ofReal (L / C0)⁻¹ = C0.toNNReal * ENNReal.ofReal L⁻¹ := by
      change _ = ENNReal.ofReal C0 * _
      rw [← ENNReal.ofReal_mul hC0'.le]
      congr 1
      field_simp
    have e2 : ∀ τ, om ((L / C0)⁻¹ * (τ - s j)) *
        En (Ψ j) (f j) n (a + s + sg j (τ - s j)) ≤
        4 * (om (L⁻¹ * τ) * En (Ψ j) (f j) n (a + Function.update s j τ)) := by
      intro τ
      have e3 : a + s + sg j (τ - s j) = a + Function.update s j τ := by
        rw [add_assoc]
        congr 1
        ext i
        by_cases hi : i = j
        · subst hi
          simp [sg]
        · simp [sg, hi]
      rw [e3, ← mul_assoc]
      refine mul_le_mul_left ?_ _
      have a1 : om ((L / C0)⁻¹ * (τ - s j)) ≤ om (L⁻¹ * (τ - s j)) := by
        refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_)
        have : (L / C0)⁻¹ * (τ - s j) = C0 * (L⁻¹ * (τ - s j)) := by field_simp
        rw [this, mul_pow]
        nlinarith [sq_nonneg (L⁻¹ * (τ - s j)), one_le_pow₀ hC0 (n := 2)]
      have a2 := om_shift (L⁻¹ * (τ - s j)) (L⁻¹ * s j)
      rw [← mul_add, sub_add_cancel] at a2
      refine a1.trans (a2.trans (mul_le_mul_left ?_ _))
      rw [← ENNReal.ofReal_ofNat]
      refine ENNReal.ofReal_le_ofReal ?_
      have b1 : L⁻¹ * s j ≤ 1 := by
        rw [inv_mul_le_one₀ hL]
        exact hs.2 j
      have b2 : 0 ≤ L⁻¹ * s j := mul_nonneg (by positivity) (hs.1 j)
      nlinarith
    rw [e1]
    calc _ ≤ C1 * (C0.toNNReal * ENNReal.ofReal L⁻¹) * ∫⁻ τ, 4 * (om (L⁻¹ * τ) *
            En (Ψ j) (f j) n (a + Function.update s j τ)) :=
          mul_le_mul_right (lintegral_mono e2) _
      _ = _ := by
          rw [lintegral_const_mul' _ _ (by norm_num)]
          ring
  -- the integrals of the line averages
  have p2 : ∀ j, ∫⁻ s in Icc (0 : V) (fun _ ↦ L), H j s ≤
      lam * (ENNReal.ofReal L⁻¹ ^ 3 * En (Ψ j) (f j) (n * N) a) := by
    intro j
    have := mE j
    refine (lintegral_line_le j hL (E := fun x ↦ En (Ψ j) (f j) n (a + x)) (by fun_prop)).trans ?_
    have h1 := En_average (Ψ j) (h.meas j) (f j) (h.adm j) n hn L hLn a
    have h2 := hC2 A (Ψ j) (h.meas j) (f j) (h.adm j) n N hn hN
      (fun ξ η a b c ↦ h.sep j (n * N) (Nat.mul_pos hn hN) ξ η a b c) a
    calc _ ≤ 4 * ENNReal.ofReal L * (ENNReal.ofReal (6 * Real.pi * n) ^ 3 *
          (C2 * ((2 * A + 1) ^ 2 : ℕ) * En (Ψ j) (f j) (n * N) a)) :=
          mul_le_mul_right (h1.trans (mul_le_mul_right h2 _)) _
      _ = 4 * ENNReal.ofReal L * (ENNReal.ofReal (6 * Real.pi * n) ^ 3 *
          (C2 * ((2 * A + 1) ^ 2 : ℕ) * En (Ψ j) (f j) (n * N) a)) *
            (ENNReal.ofReal L⁻¹ * y) ^ 3 := by rw [hy1, one_pow, mul_one]
      _ = _ := by
          rw [hlam]
          ring
  have hind : ∀ j x τ, H j (Function.update x j τ) = H j x := by
    intro j x τ
    simp only [H, Function.update_idem]
  have p3 := loomis_whitney (L := L) hH hind
  have p4 : ∫⁻ s in Icc (0 : V) (fun _ ↦ L), Gn Ψ f n (a + s) ≤
      κ ^ (3 / 2 : ℝ) * ∫⁻ s in Icc (0 : V) (fun _ ↦ L), ∏ j, H j s ^ (1 / 2 : ℝ) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
    rw [← prod_half_mul]
    exact Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow (p1 s hs j) (by norm_num)
  have p5 : ∏ j, (∫⁻ s in Icc (0 : V) (fun _ ↦ L), H j s) ^ (1 / 2 : ℝ) ≤
      lam ^ (3 / 2 : ℝ) * Gn Ψ f (n * N) a := by
    rw [Gn, ← prod_half_mul]
    exact Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow (p2 j) (by norm_num)
  have hkl : κ * lam = K * y ^ 3 := by
    have e6 : ENNReal.ofReal (6 * Real.pi * n) = (6 * Real.pi).toNNReal * x := by
      change _ = ENNReal.ofReal (6 * Real.pi) * _
      rw [← ENNReal.ofReal_mul (by positivity)]
    rw [hκ, hlam, e6, hK]
    calc _ = (4 * C1 * C0.toNNReal * 4 * (6 * Real.pi).toNNReal ^ 3 * C2 *
          ((2 * A + 1) ^ 2 : ℕ) : ℝ≥0∞) * y ^ 3 * (ENNReal.ofReal (n : ℝ)⁻¹ * x) ^ 3 *
            (ENNReal.ofReal L⁻¹ * y) := by ring
      _ = _ := by
          rw [hx1, hy1]
          push_cast
          ring
  have hy0 : y ^ (3 / 2 : ℝ) ≠ 0 := by
    rw [hy]
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hL) ENNReal.ofReal_ne_top).ne'
  have hyt : y ^ (3 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    ENNReal.ofReal_ne_top
  refine (ENNReal.mul_le_mul_iff_right hy0 hyt).1 ?_
  calc y ^ (3 / 2 : ℝ) * ∫⁻ s in Icc (0 : V) (fun _ ↦ L), Gn Ψ f n (a + s)
      ≤ κ ^ (3 / 2 : ℝ) * (y ^ (3 / 2 : ℝ) *
          ∫⁻ s in Icc (0 : V) (fun _ ↦ L), ∏ j, H j s ^ (1 / 2 : ℝ)) :=
        (mul_le_mul_right p4 _).trans (le_of_eq (by ring))
    _ ≤ κ ^ (3 / 2 : ℝ) * (lam ^ (3 / 2 : ℝ) * Gn Ψ f (n * N) a) :=
        mul_le_mul_right (p3.trans p5) _
    _ = (K * y ^ 3) ^ (3 / 2 : ℝ) * Gn Ψ f (n * N) a := by
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hkl]
    _ = _ := by
        have e7 : (y ^ 3) ^ (3 / 2 : ℝ) = y ^ (3 / 2 : ℝ) * y ^ 3 := by
          rw [← ENNReal.rpow_natCast y 3, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
          norm_num
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e7,
          ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
        ring

private theorem volume_cube (L : ℝ) :
    volume (Icc (0 : V) (fun _ ↦ L)) = ENNReal.ofReal L ^ 3 := by
  rw [Real.volume_Icc_pi]
  simp

private theorem ww_shift_le {R : ℝ} (hR : 0 < R) {a s : V} (hs : ∀ i, |s i| ≤ R) :
    ww (R⁻¹ • (a + s)) ≤ 64 * ww (R⁻¹ • a) := by
  have h1 := ww_shift (R⁻¹ • (a + s)) (-(R⁻¹ • s))
  have h2 : pw (-(R⁻¹ • s)) ≤ ENNReal.ofReal (2 * (1 + 1 ^ 2)) ^ 3 := by
    refine pw_le fun i ↦ ?_
    rw [Pi.neg_apply, abs_neg, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hR),
      inv_mul_le_one₀ hR]
    exact hs i
  norm_num at h2
  rw [smul_add, add_neg_cancel_right] at h1
  rw [smul_add]
  exact h1.trans (mul_le_mul_left h2 _)

/-- One step of the induction on scales, integrated over space. -/
private theorem step_global (C0 : ℝ) (hC0 : 1 ≤ C0) (A : ℕ) : ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (N : ℕ)
    (_ : 0 < N)
    (Ψ : Fin 3 → P → V) (f : Fin 3 → P → ℂ) (_ : TriData C0 A N Ψ f) (n : ℕ) (_ : 0 < n) (R : ℝ)
    (_ : ((n * N : ℕ) : ℝ) ≤ R),
    ∫⁻ a, Gn Ψ f n a * ww (R⁻¹ • a) ≤ C * ∫⁻ a, Gn Ψ f (n * N) a * ww (R⁻¹ • a) := by
  obtain ⟨C, hC⟩ := step_local C0 hC0 A
  refine ⟨64 * C + 1, le_add_self, fun N hN Ψ f h n hn R hR ↦ ?_⟩
  set L : ℝ := ((n * N : ℕ) : ℝ) with hLdef
  have hL : 0 < L := by
    rw [hLdef]
    exact_mod_cast Nat.mul_pos hn hN
  have hR0 : 0 < R := hL.trans_le hR
  have mG := measurable_Gn h n
  have hy0 : ENNReal.ofReal L ^ 3 ≠ 0 := by simp [hL]
  have hyt : ENNReal.ofReal L ^ 3 ≠ ⊤ := by simp
  refine (ENNReal.mul_le_mul_iff_right hy0 hyt).1 ?_
  calc ENNReal.ofReal L ^ 3 * ∫⁻ a, Gn Ψ f n a * ww (R⁻¹ • a)
      = ∫⁻ s in Icc (0 : V) (fun _ ↦ L), ∫⁻ a, Gn Ψ f n (a + s) * ww (R⁻¹ • (a + s)) := by
        simp only [← lintegral_shift (fun a ↦ Gn Ψ f n a * ww (R⁻¹ • a))]
        rw [setLIntegral_const, volume_cube L, mul_comm]
    _ ≤ ∫⁻ s in Icc (0 : V) (fun _ ↦ L), ∫⁻ a, 64 * (Gn Ψ f n (a + s) * ww (R⁻¹ • a)) := by
        refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ lintegral_mono fun a ↦ ?_
        refine (mul_le_mul_right (ww_shift_le hR0 fun i ↦ ?_) _).trans (le_of_eq (by ring))
        rw [abs_of_nonneg (hs.1 i)]
        exact (hs.2 i).trans hR
    _ = ∫⁻ a, 64 * (ww (R⁻¹ • a) * ∫⁻ s in Icc (0 : V) (fun _ ↦ L), Gn Ψ f n (a + s)) := by
        rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
        refine lintegral_congr fun a ↦ ?_
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_mul_const' _ _ (ww_ne_top _),
          mul_comm (ww _)]
    _ ≤ ∫⁻ a, 64 * (ww (R⁻¹ • a) * (C * ENNReal.ofReal L ^ 3 * Gn Ψ f (n * N) a)) :=
        lintegral_mono fun a ↦ mul_le_mul_right (mul_le_mul_right (hC N hN Ψ f h n hn a) _) _
    _ = 64 * C * ENNReal.ofReal L ^ 3 * ∫⁻ a, Gn Ψ f (n * N) a * ww (R⁻¹ • a) := by
        rw [← lintegral_const_mul' _ _ (by finiteness)]
        refine lintegral_congr fun a ↦ ?_
        ring
    _ ≤ _ := by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal L ^ 3)]
        refine mul_le_mul_left (mul_le_mul_left ?_ _) _
        push_cast
        exact le_self_add

private theorem iterate_global (C0 : ℝ) (hC0 : 1 ≤ C0) (A : ℕ) : ∃ C : ℝ≥0, 1 ≤ C ∧
    ∀ (N : ℕ) (_ : 0 < N) (Ψ : Fin 3 → P → V) (f : Fin 3 → P → ℂ) (_ : TriData C0 A N Ψ f)
    (R : ℝ) (k : ℕ) (_ : ((N ^ k : ℕ) : ℝ) ≤ R),
    ∫⁻ a, Gn Ψ f 1 a * ww (R⁻¹ • a) ≤ C ^ k * ∫⁻ a, Gn Ψ f (N ^ k) a * ww (R⁻¹ • a) := by
  obtain ⟨C, hC1, hC⟩ := step_global C0 hC0 A
  refine ⟨C, hC1, fun N hN Ψ f h R k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    intro hR
    have hle : ((N ^ k : ℕ) : ℝ) ≤ R := by
      refine le_trans ?_ hR
      exact_mod_cast Nat.pow_le_pow_right hN (Nat.le_succ k)
    refine (ih hle).trans ?_
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_right ?_ _
    have := hC N hN Ψ f h (N ^ k) (Nat.pow_pos hN) R (by rwa [← pow_succ])
    rwa [← pow_succ] at this

/-- The `L²` size of a density. -/
private def l2 (f : P → ℂ) : ℝ≥0∞ := (∫⁻ ξ, ‖f ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ)

/-- The trivial bound for the energy at the top scale. -/
private theorem En_le {Ψ : P → V} {f : P → ℂ} (hf : Adm f) {n : ℕ} (hn : 0 < n) (a : V) :
    ENNReal.ofReal (n : ℝ)⁻¹ ^ 3 * En Ψ f n a ≤
      ENNReal.ofReal Real.pi ^ 3 * ENNReal.ofReal (n : ℝ)⁻¹ ^ 2 * ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ m ∈ grid n, ∫⁻ t, ‖Ext volume Ψ (pc n m f) t‖ₑ ^ 2 * ww ((n : ℝ)⁻¹ • (t - a)) ≤
      ENNReal.ofReal (Real.pi * n) ^ 3 * ENNReal.ofReal (n : ℝ)⁻¹ ^ 2 *
        ∫⁻ ξ, ‖pc n m f ξ‖ₑ ^ 2 := by
    intro m _
    calc _ ≤ ∫⁻ t, (∫⁻ ξ, ‖pc n m f ξ‖ₑ) ^ 2 * ww ((n : ℝ)⁻¹ • (t - a)) :=
          lintegral_mono fun t ↦ mul_le_mul_left (pow_le_pow_left' (enorm_Ext_le _ _ _ _) 2) _
      _ = (∫⁻ ξ, ‖pc n m f ξ‖ₑ) ^ 2 * ENNReal.ofReal (Real.pi * n) ^ 3 := by
          rw [lintegral_const_mul' _ _ (by simpa using (hf.pc n m).lintegral_lt_top.ne),
            ← lintegral_ww hn', lintegral_shift _ a]
          simp only [add_sub_cancel_right]
      _ ≤ _ := (mul_le_mul_left (sq_lintegral_pc_le hn m hf) _).trans (le_of_eq (by ring))
  rw [En]
  refine (mul_le_mul_right (Finset.sum_le_sum h1) _).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, sum_lintegral_pc hn hf (G := fun z ↦ ‖z‖ₑ ^ 2) (by fun_prop) (by simp),
    ENNReal.ofReal_mul Real.pi_pos.le]
  calc _ = (ENNReal.ofReal (n : ℝ)⁻¹ * ENNReal.ofReal n) ^ 3 * (ENNReal.ofReal Real.pi ^ 3 *
        ENNReal.ofReal (n : ℝ)⁻¹ ^ 2 * ∫⁻ ξ, ‖f ξ‖ₑ ^ 2) := by ring
    _ = _ := by rw [ofReal_inv_mul hn', one_pow, one_mul]

private theorem Gn_le {Ψ : Fin 3 → P → V} {f : Fin 3 → P → ℂ} (hf : ∀ j, Adm (f j)) {n : ℕ}
    (hn : 0 < n) (a : V) : Gn Ψ f n a ≤
      (ENNReal.ofReal Real.pi ^ 3) ^ (3 / 2 : ℝ) * ENNReal.ofReal (n : ℝ)⁻¹ ^ 3 *
        ∏ j, l2 (f j) := by
  have h : ∀ j, (ENNReal.ofReal (n : ℝ)⁻¹ ^ 3 * En (Ψ j) (f j) n a) ^ (1 / 2 : ℝ) ≤
      (ENNReal.ofReal Real.pi ^ 3 * ENNReal.ofReal (n : ℝ)⁻¹ ^ 2 *
        ∫⁻ ξ, ‖f j ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := fun j ↦
    ENNReal.rpow_le_rpow (En_le (hf j) hn a) (by norm_num)
  refine (Finset.prod_le_prod fun j _ ↦ h j).trans (le_of_eq ?_)
  rw [prod_half_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 2
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]
  norm_num

/-- The bottom scale controls the product of the extensions. -/
private theorem prod_le_Gn (C0 : ℝ) (hC0 : 1 ≤ C0) : ∃ C : ℝ≥0, ∀ (A N : ℕ)
    (Ψ : Fin 3 → P → V) (f : Fin 3 → P → ℂ) (_ : TriData C0 A N Ψ f) (t : V),
    ∏ j, ‖Ext volume (Ψ j) (f j) t‖ₑ ≤ C * Gn Ψ f 1 t := by
  obtain ⟨C, hC⟩ := exists_local_cube
  set K : ℝ≥0 := (C * C0.toNNReal ^ 3) ^ 2 * Real.pi.toNNReal ^ 3 with hK
  refine ⟨K ^ (3 / 2 : ℝ), fun A N Ψ f h t ↦ ?_⟩
  have hC0' : 0 < C0 := by linarith
  have h1 : ∀ j, ‖Ext volume (Ψ j) (f j) t‖ₑ ^ 2 ≤
      K * (ENNReal.ofReal ((1 : ℕ) : ℝ)⁻¹ ^ 3 * En (Ψ j) (f j) 1 t) := by
    intro j
    set F := Ext volume (Ψ j) (f j) with hF
    have hFm : Measurable F := (continuous_Ext (h.meas j) (h.adm j).integrable).measurable
    have hθ : ∃ θ : V, ∀ ξ, f j ξ ≠ 0 → ∀ k, |Ψ j ξ k - θ k| ≤ (C0⁻¹)⁻¹ := by
      by_cases h0 : ∃ ξ, f j ξ ≠ 0
      · obtain ⟨η, hη⟩ := h0
        refine ⟨Ψ j η, fun ξ hξ k ↦ (h.lip j ξ η hξ hη k).trans ?_⟩
        rw [inv_inv]
        have hb : ‖ξ - η‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
          have a1 := (h.adm j).mem hξ i
          have a2 := (h.adm j).mem hη i
          rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
          constructor <;> linarith
        nlinarith [norm_nonneg (ξ - η)]
      · push Not at h0
        exact ⟨0, fun ξ hξ ↦ absurd (h0 ξ) hξ⟩
    obtain ⟨θ, hθ⟩ := hθ
    have h2 := hC volume (Ψ j) (f j) (h.meas j) (h.adm j).integrable C0⁻¹ θ (by positivity) hθ t
    have h3 : ‖F t‖ₑ ≤ (C * C0.toNNReal ^ 3 : ℝ≥0) * ∫⁻ v, ww v * ‖F (t + v)‖ₑ := by
      refine h2.trans ?_
      rw [inv_inv]
      push_cast
      refine mul_le_mul' le_rfl (lintegral_mono fun v ↦ mul_le_mul_left ?_ _)
      refine Finset.prod_le_prod fun i _ ↦ ENNReal.ofReal_le_ofReal
        (one_div_le_one_div_of_le (by positivity) ?_)
      rw [Pi.smul_apply, smul_eq_mul, mul_pow]
      nlinarith [sq_nonneg (v i), one_le_pow₀ hC0 (n := 2)]
    have h4 : ∫⁻ v, ww v = Real.pi.toNNReal ^ 3 := by
      change _ = ENNReal.ofReal Real.pi ^ 3
      have := lintegral_ww one_pos
      simpa using this
    have h5 : ENNReal.ofReal ((1 : ℕ) : ℝ)⁻¹ ^ 3 * En (Ψ j) (f j) 1 t =
        ∫⁻ v, ww v * ‖F (t + v)‖ₑ ^ 2 := by
      have hg : grid 1 = {0} := by
        ext m
        rw [grid, Fintype.mem_piFinset, Finset.mem_singleton, funext_iff]
        simp only [Finset.mem_Ico, Pi.zero_apply]
        refine forall_congr' fun i ↦ ?_
        omega
      have hpc : pc 1 0 (f j) = f j := by
        ext ξ
        have := sum_pc one_pos (h.adm j).supp ξ
        rwa [hg, Finset.sum_singleton] at this
      rw [En, hg, Finset.sum_singleton, hpc, lintegral_shift _ t]
      simp only [Nat.cast_one, inv_one, ENNReal.ofReal_one, one_pow, one_mul, one_smul,
        add_sub_cancel_right]
      refine lintegral_congr fun v ↦ ?_
      rw [add_comm v t, mul_comm]
    rw [h5]
    refine (pow_le_pow_left' h3 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_right (jensen_sq measurable_ww (by fun_prop)) _).trans (le_of_eq ?_)
    rw [h4, hK]
    push_cast
    ring
  have h6 : ∀ j, ‖Ext volume (Ψ j) (f j) t‖ₑ ≤
      (K * (ENNReal.ofReal ((1 : ℕ) : ℝ)⁻¹ ^ 3 * En (Ψ j) (f j) 1 t)) ^ (1 / 2 : ℝ) := by
    intro j
    refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow (h1 j) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  refine (Finset.prod_le_prod fun j _ ↦ h6 j).trans (le_of_eq ?_)
  rw [prod_half_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num), Gn]

/-- The trilinear estimate, with the number of induction steps explicit. -/
private theorem trilinear_core (C0 : ℝ) (hC0 : 1 ≤ C0) (A : ℕ) : ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (N : ℕ)
    (_ : 0 < N),
    ∃ K : ℝ≥0, ∀ (Ψ : Fin 3 → P → V) (f : Fin 3 → P → ℂ) (_ : TriData C0 A N Ψ f) (R : ℝ) (k : ℕ)
    (_ : ((N ^ k : ℕ) : ℝ) ≤ R) (_ : R ≤ ((N ^ (k + 1) : ℕ) : ℝ)),
    ∫⁻ t in Metric.closedBall 0 R, ∏ j, ‖Ext volume (Ψ j) (f j) t‖ₑ ≤
      K * C ^ k * ∏ j, l2 (f j) := by
  obtain ⟨C, hC1, hC⟩ := iterate_global C0 hC0 A
  obtain ⟨C2, hC2⟩ := prod_le_Gn C0 hC0
  refine ⟨C, hC1, fun N hN ↦ ⟨C2 * 8 * ((Real.pi.toNNReal ^ 3) ^ (3 / 2 : ℝ) *
    (Real.pi.toNNReal * N) ^ 3), fun Ψ f h R k hR hR' ↦ ?_⟩⟩
  have hNk : (0 : ℝ) < ((N ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hN
  have hR0 : 0 < R := hNk.trans_le hR
  have mG := measurable_Gn h 1
  have h1 : ∀ t ∈ Metric.closedBall (0 : V) R, ∏ j, ‖Ext volume (Ψ j) (f j) t‖ₑ ≤
      C2 * 8 * (Gn Ψ f 1 t * ww (R⁻¹ • t)) := by
    intro t ht
    have h8 : 1 ≤ 8 * ww (R⁻¹ • t) := by
      have a1 := ww_shift 0 (R⁻¹ • t)
      rw [zero_add] at a1
      have a2 : pw (R⁻¹ • t) ≤ ENNReal.ofReal (2 * (1 + 1 ^ 2)) ^ 3 := by
        refine pw_le fun i ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hR0), inv_mul_le_one₀ hR0]
        exact (norm_le_pi_norm t i).trans (by simpa using ht)
      have a3 : ∀ i, om ((R⁻¹ • t) i) ≥ ENNReal.ofReal (1 / 2) := by
        intro i
        refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_)
        have b1 : |(R⁻¹ • t) i| ≤ 1 := by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hR0),
            inv_mul_le_one₀ hR0]
          exact (norm_le_pi_norm t i).trans (by simpa using ht)
        nlinarith [sq_abs ((R⁻¹ • t) i), abs_nonneg ((R⁻¹ • t) i)]
      calc (1 : ℝ≥0∞) = 8 * ∏ _i : Fin 3, ENNReal.ofReal (1 / 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_ofNat,
              ← ENNReal.ofReal_mul (by norm_num)]
            norm_num
        _ ≤ _ := mul_le_mul_right (Finset.prod_le_prod fun i _ ↦ a3 i) _
    calc _ ≤ C2 * Gn Ψ f 1 t * 1 := by
          rw [mul_one]
          exact hC2 A N Ψ f h t
      _ ≤ C2 * Gn Ψ f 1 t * (8 * ww (R⁻¹ • t)) := mul_le_mul_right h8 _
      _ = _ := by ring
  have hRn : ENNReal.ofReal ((N ^ k : ℕ) : ℝ)⁻¹ * ENNReal.ofReal R ≤ N := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hNk]
    refine hR'.trans (le_of_eq ?_)
    push_cast
    ring
  calc ∫⁻ t in Metric.closedBall 0 R, ∏ j, ‖Ext volume (Ψ j) (f j) t‖ₑ
      ≤ ∫⁻ t in Metric.closedBall 0 R, C2 * 8 * (Gn Ψ f 1 t * ww (R⁻¹ • t)) :=
        setLIntegral_mono' Metric.isClosed_closedBall.measurableSet h1
    _ ≤ C2 * 8 * ∫⁻ t, Gn Ψ f 1 t * ww (R⁻¹ • t) := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
        exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ ≤ C2 * 8 * (C ^ k * ∫⁻ t, ((ENNReal.ofReal Real.pi ^ 3) ^ (3 / 2 : ℝ) *
          ENNReal.ofReal ((N ^ k : ℕ) : ℝ)⁻¹ ^ 3 * ∏ j, l2 (f j)) * ww (R⁻¹ • t)) := by
        refine mul_le_mul_right ((hC N hN Ψ f h R k hR).trans (mul_le_mul_right ?_ _)) _
        exact lintegral_mono fun t ↦ mul_le_mul_left (Gn_le h.adm (Nat.pow_pos hN) t) _
    _ = C2 * 8 * (C ^ k * (((ENNReal.ofReal Real.pi ^ 3) ^ (3 / 2 : ℝ) *
          ENNReal.ofReal Real.pi ^ 3 * (ENNReal.ofReal ((N ^ k : ℕ) : ℝ)⁻¹ *
            ENNReal.ofReal R) ^ 3 * ∏ j, l2 (f j)))) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_ww hR0,
          ENNReal.ofReal_mul Real.pi_pos.le]
        ring
    _ ≤ C2 * 8 * (C ^ k * (((ENNReal.ofReal Real.pi ^ 3) ^ (3 / 2 : ℝ) *
          ENNReal.ofReal Real.pi ^ 3 * (N : ℝ≥0∞) ^ 3 * ∏ j, l2 (f j)))) := by gcongr
    _ = _ := by
        push_cast
        rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
        push_cast
        change _ = (C2 : ℝ≥0∞) * 8 * ((ENNReal.ofReal Real.pi ^ 3) ^ (3 / 2 : ℝ) *
          (ENNReal.ofReal Real.pi * N) ^ 3) * C ^ k * _
        ring

/-! ### Phases close to the paraboloid -/

/-- Measurable phases `φ` vanishing at `0` that approximate `|ξ|² / 2` on `Q0`, with gradient
map `G` vanishing at `0` and approximating the identity on `Q0`. -/
private structure Phase (φ : P → ℝ) (G : P → P) : Prop where
  meas : Measurable φ
  phi_zero : φ 0 = 0
  grad_zero : G 0 = 0
  lip : ∀ ξ ∈ Q0, ∀ η ∈ Q0, ∀ i, |G ξ i - G η i - (ξ i - η i)| ≤ 1 / 1000 * ‖ξ - η‖
  tay : ∀ ξ ∈ Q0, ∀ η ∈ Q0, |φ ξ - φ η - (G η 0 * (ξ 0 - η 0) + G η 1 * (ξ 1 - η 1)) -
    ((ξ 0 - η 0) ^ 2 + (ξ 1 - η 1) ^ 2) / 2| ≤ 1 / 1000 * ‖ξ - η‖ ^ 2

/-- The graph of a phase. -/
private def Su (φ : P → ℝ) (ξ : P) : V := ![ξ 0, ξ 1, φ ξ]

private theorem measurable_Su {φ : P → ℝ} (hφ : Measurable φ) : Measurable (Su φ) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  fin_cases i
  · exact measurable_pi_apply 0
  · exact measurable_pi_apply 1
  · exact hφ

/-- The planar determinant. -/
private def wd (a b : P) : ℝ := a 0 * b 1 - a 1 * b 0

private theorem zero_mem_Q0 : (0 : P) ∈ Q0 := fun i ↦ by simp

private theorem abs_coord_le (ξ : P) (i : Fin 2) : |ξ i| ≤ ‖ξ‖ := norm_le_pi_norm ξ i

private theorem norm_sub_le_one {ξ η : P} (h1 : ξ ∈ Q0) (h2 : η ∈ Q0) : ‖ξ - η‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
    have a1 := h1 i
    have a2 := h2 i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith

private theorem Phase.grad_sub {φ : P → ℝ} {G : P → P} (h : Phase φ G) {ξ η : P} (h1 : ξ ∈ Q0)
    (h2 : η ∈ Q0) (i : Fin 2) : |G ξ i - G η i| ≤ 1001 / 1000 * ‖ξ - η‖ := by
  have a := abs_le.1 (h.lip ξ h1 η h2 i)
  have b := abs_le.1 (abs_coord_le (ξ - η) i)
  rw [Pi.sub_apply] at b
  rw [abs_le]
  constructor <;> linarith

private theorem Phase.grad_le {φ : P → ℝ} {G : P → P} (h : Phase φ G) {ξ : P} (h1 : ξ ∈ Q0)
    (i : Fin 2) : |G ξ i| ≤ 2 := by
  have a := h.grad_sub h1 zero_mem_Q0 i
  have b := norm_sub_le_one h1 zero_mem_Q0
  rw [h.grad_zero, Pi.zero_apply, sub_zero] at a
  linarith

private theorem Phase.sub_grad {φ : P → ℝ} {G : P → P} (h : Phase φ G) {ξ η c : P} (h1 : ξ ∈ Q0)
    (h2 : η ∈ Q0) (h3 : c ∈ Q0) :
    |φ ξ - φ η - (G c 0 * (ξ 0 - η 0) + G c 1 * (ξ 1 - η 1))| ≤
      (3 * ‖η - c‖ + 2 * ‖ξ - η‖) * ‖ξ - η‖ := by
  have t := h.tay ξ h1 η h2
  have g0 := h.grad_sub h2 h3 0
  have g1 := h.grad_sub h2 h3 1
  have d0 := abs_coord_le (ξ - η) 0
  have d1 := abs_coord_le (ξ - η) 1
  rw [Pi.sub_apply] at d0 d1
  have n1 := norm_nonneg (ξ - η)
  have n2 := norm_nonneg (η - c)
  have p0 : |(G η 0 - G c 0) * (ξ 0 - η 0)| ≤ 1001 / 1000 * ‖η - c‖ * ‖ξ - η‖ := by
    rw [abs_mul]
    gcongr
  have p1 : |(G η 1 - G c 1) * (ξ 1 - η 1)| ≤ 1001 / 1000 * ‖η - c‖ * ‖ξ - η‖ := by
    rw [abs_mul]
    gcongr
  have q0 : (ξ 0 - η 0) ^ 2 ≤ ‖ξ - η‖ ^ 2 := sq_le_sq' (by linarith [neg_abs_le (ξ 0 - η 0)])
    ((le_abs_self _).trans d0)
  have q1 : (ξ 1 - η 1) ^ 2 ≤ ‖ξ - η‖ ^ 2 := sq_le_sq' (by linarith [neg_abs_le (ξ 1 - η 1)])
    ((le_abs_self _).trans d1)
  have n3 := mul_nonneg n2 n1
  rw [abs_le] at t p0 p1 ⊢
  constructor <;> nlinarith [sq_nonneg (ξ 0 - η 0), sq_nonneg (ξ 1 - η 1)]

/-! ### Linear changes of variables -/

private theorem lintegral_matrix (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det ≠ 0) {F : V → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, F x = ENNReal.ofReal |M.det| * ∫⁻ t, F (M.mulVec t) := by
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hM
  have hm : Measurable fun t : V ↦ M.mulVec t := (Continuous.matrix_mulVec continuous_const
    continuous_id).measurable
  have e : ∫⁻ t, F (M.mulVec t) = ENNReal.ofReal |M.det⁻¹| * ∫⁻ x, F x := by
    rw [← lintegral_map hF hm]
    have : Measure.map (fun t : V ↦ M.mulVec t) volume = ENNReal.ofReal |M.det⁻¹| • volume := h
    rw [this, lintegral_smul_measure, smul_eq_mul]
  rw [e, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hM, abs_one,
    ENNReal.ofReal_one, one_mul]

/-- The matrix whose columns are the normals at three points. -/
private def nm (g : Fin 3 → P) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(g 0 0), -(g 1 0), -(g 2 0); -(g 0 1), -(g 1 1), -(g 2 1); 1, 1, 1]

private theorem det_nm (g : Fin 3 → P) : (nm g).det = wd (g 1 - g 0) (g 2 - g 0) := by
  rw [nm, Matrix.det_fin_three]
  simp [wd]
  ring

/-- The phase in the coordinates dual to three normals. -/
private def Ps (φ : P → ℝ) (g : Fin 3 → P) (ξ : P) : V :=
  fun k ↦ φ ξ - (g k 0 * ξ 0 + g k 1 * ξ 1)

private theorem dot_nm (φ : P → ℝ) (g : Fin 3 → P) (t : V) (ξ : P) :
    dot ((nm g).mulVec t) (Su φ ξ) = dot t (Ps φ g ξ) := by
  simp [dot, nm, Su, Ps, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private theorem nm_bound {g : Fin 3 → P} (hg : ∀ j i, |g j i| ≤ 2) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1)
    (hw : θ ≤ |wd (g 1 - g 0) (g 2 - g 0)|) {t : V} {R : ℝ}
    (h : ∀ i, |(nm g).mulVec t i| ≤ R) (k : Fin 3) : |t k| ≤ 100 / θ * R := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [nm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val] at h0 h1 h2
  set x0 := -(g 0 0) * t 0 + -(g 1 0) * t 1 + -(g 2 0) * t 2 with hx0
  set x1 := -(g 0 1) * t 0 + -(g 1 1) * t 1 + -(g 2 1) * t 2 with hx1
  set x2 := 1 * t 0 + 1 * t 1 + 1 * t 2 with hx2
  set w := wd (g 1 - g 0) (g 2 - g 0) with hwd
  have hR : 0 ≤ R := (abs_nonneg _).trans h0
  have bd : ∀ a b : ℝ, |a| ≤ 2 → |b| ≤ 2 → |a - b| ≤ 4 := fun a b ha hb ↦
    (abs_sub _ _).trans (by linarith)
  have ep : ∀ (j : Fin 3) (i : Fin 2) (z : ℝ), |z| ≤ R → |z + x2 * g j i| ≤ 3 * R := by
    intro j i z hz
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [hg j i, abs_nonneg x2, abs_nonneg (g j i), mul_le_mul h2 (hg j i) (abs_nonneg _) hR]
  have pr : ∀ a b c d : ℝ, |a| ≤ 3 * R → |b| ≤ 4 → |c| ≤ 3 * R → |d| ≤ 4 →
      |a * b - c * d| ≤ 24 * R := by
    intro a b c d ha hb hc hd
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul ha hb (abs_nonneg _) (by positivity),
      mul_le_mul hc hd (abs_nonneg _) (by positivity)]
  have t1 : t 1 * w = -((x0 + x2 * g 0 0) * (g 2 1 - g 0 1) -
      (x1 + x2 * g 0 1) * (g 2 0 - g 0 0)) := by
    rw [hwd, wd, hx0, hx1, hx2]
    simp only [Pi.sub_apply]
    ring
  have t2 : t 2 * w = (x0 + x2 * g 0 0) * (g 1 1 - g 0 1) -
      (x1 + x2 * g 0 1) * (g 1 0 - g 0 0) := by
    rw [hwd, wd, hx0, hx1, hx2]
    simp only [Pi.sub_apply]
    ring
  have dv : ∀ s : ℝ, |s * w| ≤ 24 * R → |s| ≤ 24 / θ * R := by
    intro s hs
    rw [abs_mul] at hs
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
    exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans hs
  have b1 : |t 1| ≤ 24 / θ * R := dv _ (by
    rw [t1, abs_neg]
    exact pr _ _ _ _ (ep 0 0 _ h0) (bd _ _ (hg _ _) (hg _ _)) (ep 0 1 _ h1)
      (bd _ _ (hg _ _) (hg _ _)))
  have b2 : |t 2| ≤ 24 / θ * R := dv _ (by
    rw [t2]
    exact pr _ _ _ _ (ep 0 0 _ h0) (bd _ _ (hg _ _) (hg _ _)) (ep 0 1 _ h1)
      (bd _ _ (hg _ _) (hg _ _)))
  have hRθ : R ≤ 1 / θ * R := le_mul_of_one_le_left hR (by rw [one_le_div hθ]; exact hθ1)
  have e24 : 24 / θ * R = 24 * (1 / θ * R) := by ring
  have e100 : 100 / θ * R = 100 * (1 / θ * R) := by ring
  rw [e24] at b1 b2
  rw [e100]
  have b0 : |t 0| ≤ 49 * (1 / θ * R) := by
    have : t 0 = x2 - t 1 - t 2 := by rw [hx2]; ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    have := abs_sub x2 (t 1)
    linarith
  have hp : 0 ≤ 1 / θ * R := by positivity
  fin_cases k
  · exact b0.trans (by linarith)
  · exact b1.trans (by linarith)
  · exact b2.trans (by linarith)

/-! ### Verification of the trilinear hypotheses -/

private theorem triData_of_phase {φ : P → ℝ} {G : P → P} (h : Phase φ G) {θ : ℝ} (hθ : 0 < θ)
    {A : ℕ}
    (hA : 32 / θ ≤ A) {N : ℕ} (hN : 0 < N) {f : Fin 3 → P → ℂ} (hf : ∀ j, Adm (f j))
    {c : Fin 3 → P} (hc : ∀ j, f j (c j) ≠ 0)
    (hcell : ∀ j ξ, f j ξ ≠ 0 → cell N ξ = cell N (c j))
    (hw : θ ≤ |wd (G (c 1) - G (c 0)) (G (c 2) - G (c 0))|) :
    TriData 10 A N (fun _ ↦ Ps φ fun j ↦ G (c j)) f := by
  have hcQ : ∀ j, c j ∈ Q0 := fun j ↦ (hf j).mem (hc j)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ediff : ∀ ξ η k, Ps φ (fun j ↦ G (c j)) ξ k - Ps φ (fun j ↦ G (c j)) η k =
      φ ξ - φ η - (G (c k) 0 * (ξ 0 - η 0) + G (c k) 1 * (ξ 1 - η 1)) := by
    intro ξ η k
    simp only [Ps]
    ring
  refine ⟨fun j ↦ ?_, hf, fun j ξ η h1 h2 k ↦ ?_, fun j ξ η h1 h2 ↦ ?_,
    fun j n hn ξ η h1 h2 hnr ↦ ?_⟩
  · refine measurable_pi_iff.2 fun k ↦ ?_
    have := h.meas
    unfold Ps
    fun_prop
  · rw [ediff]
    refine (h.sub_grad ((hf j).mem h1) ((hf j).mem h2) (hcQ k)).trans ?_
    have a := norm_sub_le_one ((hf j).mem h1) ((hf j).mem h2)
    have b := norm_sub_le_one ((hf j).mem h2) (hcQ k)
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · rw [ediff]
    refine (h.sub_grad ((hf j).mem h1) ((hf j).mem h2) (hcQ j)).trans ?_
    have a := cell_close_norm hN ((hcell j ξ h1).trans (hcell j η h2).symm)
    have b := cell_close_norm hN (hcell j η h2)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_eq_mul_inv]
    linarith [inv_pos.2 hN']
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hAn : (A : ℝ) * (n : ℝ)⁻¹ ≤ ‖ξ - η‖ := by
      unfold nearc at hnr
      push Not at hnr
      obtain ⟨i, hi⟩ := hnr
      refine le_trans ?_ ((cell_far hn ξ η i).trans (abs_coord_le (ξ - η) i))
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : ((A : ℤ) + 1 : ℤ) ≤ |cell n ξ i - cell n η i| := hi
      have h' : ((A : ℝ) + 1) ≤ |(cell n ξ i : ℝ) - cell n η i| := by exact_mod_cast this
      linarith
    have h32 : 32 / θ * (n : ℝ)⁻¹ ≤ ‖ξ - η‖ :=
      (mul_le_mul_of_nonneg_right hA (by positivity)).trans hAn
    by_contra hcon
    push Not at hcon
    set u := (n : ℝ)⁻¹ with hu
    have hu0 : 0 < u := by positivity
    simp only [ediff] at hcon
    set a := G (c 1) - G (c 0) with ha
    set b := G (c 2) - G (c 0) with hb
    have ga : ∀ i, |a i| ≤ 4 := fun i ↦ (abs_sub _ _).trans (by
      linarith [h.grad_le (hcQ 1) i, h.grad_le (hcQ 0) i])
    have gb : ∀ i, |b i| ≤ 4 := fun i ↦ (abs_sub _ _).trans (by
      linarith [h.grad_le (hcQ 2) i, h.grad_le (hcQ 0) i])
    set x := ξ 0 - η 0 with hx
    set y := ξ 1 - η 1 with hy
    have e1 : |a 0 * x + a 1 * y| < 2 * u := by
      have h0 := abs_lt.1 (hcon 0)
      have h1 := abs_lt.1 (hcon 1)
      have : a 0 * x + a 1 * y = (φ ξ - φ η - (G (c 0) 0 * x + G (c 0) 1 * y)) -
          (φ ξ - φ η - (G (c 1) 0 * x + G (c 1) 1 * y)) := by
        simp only [ha, Pi.sub_apply]
        ring
      rw [this, abs_lt]
      constructor <;> linarith
    have e2 : |b 0 * x + b 1 * y| < 2 * u := by
      have h0 := abs_lt.1 (hcon 0)
      have h1 := abs_lt.1 (hcon 2)
      have : b 0 * x + b 1 * y = (φ ξ - φ η - (G (c 0) 0 * x + G (c 0) 1 * y)) -
          (φ ξ - φ η - (G (c 2) 0 * x + G (c 2) 1 * y)) := by
        simp only [hb, Pi.sub_apply]
        ring
      rw [this, abs_lt]
      constructor <;> linarith
    have cr : ∀ p q r s : ℝ, |p| < 2 * u → |q| ≤ 4 → |r| < 2 * u → |s| ≤ 4 →
        |p * q - r * s| < 32 * u := by
      intro p q r s hp hq hr hs
      refine (abs_sub _ _).trans_lt ?_
      rw [abs_mul, abs_mul]
      have h1 : |p| * |q| ≤ |p| * 4 := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
      have h2 : |r| * |s| ≤ |r| * 4 := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      linarith
    have k1 : |x * wd a b| < 32 * u := by
      have : x * wd a b = (a 0 * x + a 1 * y) * b 1 - (b 0 * x + b 1 * y) * a 1 := by
        rw [wd]; ring
      rw [this]
      exact cr _ _ _ _ e1 (gb 1) e2 (ga 1)
    have k2 : |y * wd a b| < 32 * u := by
      have : y * wd a b = (b 0 * x + b 1 * y) * a 0 - (a 0 * x + a 1 * y) * b 0 := by
        rw [wd]; ring
      rw [this]
      exact cr _ _ _ _ e2 (ga 0) e1 (gb 0)
    have fin : ∀ z : ℝ, |z * wd a b| < 32 * u → |z| < 32 / θ * u := by
      intro z hz
      rw [abs_mul] at hz
      rw [div_mul_eq_mul_div, lt_div_iff₀ hθ]
      exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans_lt hz
    have : ‖ξ - η‖ < 32 / θ * u := by
      rw [pi_norm_lt_iff (by positivity)]
      intro i
      fin_cases i
      · exact fin _ k1
      · exact fin _ k2
    linarith

private theorem abs_wd_le {a b : P} {x y : ℝ} (ha : ∀ i, |a i| ≤ x) (hb : ∀ i, |b i| ≤ y) :
    |wd a b| ≤ 2 * x * y := by
  have hx : 0 ≤ x := (abs_nonneg _).trans (ha 0)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (ha 0) (hb 1) (abs_nonneg _) hx
  have h2 := mul_le_mul (ha 1) (hb 0) (abs_nonneg _) hx
  linarith

private theorem Ext_Ps (φ : P → ℝ) (g : Fin 3 → P) (f : P → ℂ) (t : V) :
    Ext volume (Su φ) f ((nm g).mulVec t) = Ext volume (Ps φ g) f t := by
  simp only [Ext, dot_nm]

private theorem l2_mono {f g : P → ℂ} (h : ∀ ξ, ‖f ξ‖ ≤ ‖g ξ‖) : l2 f ≤ l2 g := by
  refine ENNReal.rpow_le_rpow (lintegral_mono fun ξ ↦ pow_le_pow_left' ?_ 2) (by norm_num)
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h ξ)

/-- The trilinear estimate for densities supported in very small transverse cells. -/
private theorem trilinear_small {θ ε : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hε : 0 < ε) :
    ∃ (N : ℕ) (C : ℝ≥0), 0 < N ∧ ∀ (φ : P → ℝ) (G : P → P) (_ : Phase φ G) (f : Fin 3 → P → ℂ)
    (_ : ∀ j, Adm (f j))
    (_ : ∀ j ξ η, f j ξ ≠ 0 → f j η ≠ 0 → cell N ξ = cell N η)
    (_ : ∀ ξ₀ ξ₁ ξ₂, f 0 ξ₀ ≠ 0 → f 1 ξ₁ ≠ 0 → f 2 ξ₂ ≠ 0 →
      θ ≤ |wd (G ξ₁ - G ξ₀) (G ξ₂ - G ξ₀)|) (R : ℝ) (_ : 1 ≤ R),
    ∫⁻ x in Metric.closedBall 0 R, ∏ j, ‖Ext volume (Su φ) (f j) x‖ₑ ≤
      C * ENNReal.ofReal (R ^ ε) * ∏ j, l2 (f j) := by
  obtain ⟨C1, hC1, hcore⟩ := trilinear_core 10 (by norm_num) ⌈32 / θ⌉₊
  set N : ℕ := max 2 ⌈(C1 : ℝ) ^ (1 / ε)⌉₊ with hN
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN0 : 0 < N := by omega
  have hNC : (C1 : ℝ) ≤ (N : ℝ) ^ ε := by
    have h1 : (C1 : ℝ) ^ (1 / ε) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    calc (C1 : ℝ) = ((C1 : ℝ) ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul C1.coe_nonneg, one_div_mul_cancel hε.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 hε.le
  obtain ⟨K, hK⟩ := hcore N hN0
  refine ⟨N, 32 * K * ((100 / θ) ^ ε).toNNReal, hN0, fun φ G h f hf hcell hw R hR ↦ ?_⟩
  by_cases h0 : ∃ j, ∀ ξ, f j ξ = 0
  · obtain ⟨j, hj⟩ := h0
    have : ∀ x, ∏ j, ‖Ext volume (Su φ) (f j) x‖ₑ = 0 := fun x ↦
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Ext, hj])
    simp [this]
  push Not at h0
  choose c hc using h0
  have hdet : θ ≤ |wd (G (c 1) - G (c 0)) (G (c 2) - G (c 0))| :=
    hw _ _ _ (hc 0) (hc 1) (hc 2)
  have hcQ : ∀ j, c j ∈ Q0 := fun j ↦ (hf j).mem (hc j)
  set g : Fin 3 → P := fun j ↦ G (c j) with hg
  have hgb : ∀ j i, |g j i| ≤ 2 := fun j i ↦ h.grad_le (hcQ j) i
  have hM : (nm g).det ≠ 0 := by
    rw [det_nm]
    intro h0
    simp only [hg] at h0
    rw [h0, abs_zero] at hdet
    linarith
  have hdet32 : |(nm g).det| ≤ 32 := by
    rw [det_nm]
    have b1 : ∀ j i, |(g j - g 0) i| ≤ 4 := fun j i ↦ (abs_sub _ _).trans (by
      linarith [hgb j i, hgb 0 i])
    exact (abs_wd_le (b1 1) (b1 2)).trans (by norm_num)
  have hT := triData_of_phase h hθ (Nat.le_ceil _) hN0 hf hc (fun j ξ hξ ↦ hcell j _ _ hξ (hc j))
    hdet
  set R' : ℝ := 100 / θ * R with hR'
  have hR'1 : 1 ≤ R' := by
    have : 1 ≤ 100 / θ := by
      rw [one_le_div hθ]
      linarith
    nlinarith
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hR'1 (y := (N : ℝ)) (by exact_mod_cast hN2)
  have hfin := hK _ f hT R' k (by push_cast; exact hk1) (by push_cast; exact hk2.le)
  have mE : ∀ j, Measurable (Ext volume (Su φ) (f j)) := fun j ↦
    (continuous_Ext (measurable_Su h.meas) (hf j).integrable).measurable
  have hS : MeasurableSet (Metric.closedBall (0 : V) R) := Metric.isClosed_closedBall.measurableSet
  have hS' : MeasurableSet (Metric.closedBall (0 : V) R') :=
    Metric.isClosed_closedBall.measurableSet
  have hpow : (C1 : ℝ≥0∞) ^ k ≤ ((100 / θ) ^ ε).toNNReal * ENNReal.ofReal (R ^ ε) := by
    change _ ≤ ENNReal.ofReal ((100 / θ) ^ ε) * _
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by linarith),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow C1.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (C1 : ℝ) ^ k ≤ ((N : ℝ) ^ ε) ^ k := pow_le_pow_left₀ C1.coe_nonneg hNC k
      _ = ((N : ℝ) ^ k) ^ ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
            Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hk1 hε.le
  calc ∫⁻ x in Metric.closedBall 0 R, ∏ j, ‖Ext volume (Su φ) (f j) x‖ₑ
      = ENNReal.ofReal |(nm g).det| * ∫⁻ t, (Metric.closedBall (0 : V) R).indicator
          (fun x ↦ ∏ j, ‖Ext volume (Su φ) (f j) x‖ₑ) ((nm g).mulVec t) := by
        rw [← lintegral_indicator hS, lintegral_matrix _ hM]
        exact Measurable.indicator (by fun_prop) hS
    _ ≤ 32 * ∫⁻ t in Metric.closedBall 0 R', ∏ j, ‖Ext volume (Ps φ g) (f j) t‖ₑ := by
        refine mul_le_mul' ?_ ?_
        · rw [← ENNReal.ofReal_ofNat]
          exact ENNReal.ofReal_le_ofReal hdet32
        · rw [← lintegral_indicator hS']
          refine lintegral_mono fun t ↦ ?_
          by_cases ht : (nm g).mulVec t ∈ Metric.closedBall (0 : V) R
          · rw [indicator_of_mem ht, indicator_of_mem]
            · simp only [Ext_Ps, le_refl]
            · rw [mem_closedBall_zero_iff] at ht ⊢
              refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i ↦ ?_
              exact nm_bound hgb hθ hθ1 hdet (fun i ↦ (norm_le_pi_norm _ i).trans ht) i
          · rw [indicator_of_notMem ht]
            exact zero_le
    _ ≤ 32 * (K * C1 ^ k * ∏ j, l2 (f j)) := mul_le_mul_right hfin _
    _ ≤ 32 * (K * (((100 / θ) ^ ε).toNNReal * ENNReal.ofReal (R ^ ε)) * ∏ j, l2 (f j)) := by
        gcongr
    _ = _ := by
        push_cast
        ring

/-- The trilinear estimate for transverse densities. -/
private theorem trilinear_caps {θ ε : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ (φ : P → ℝ) (G : P → P) (_ : Phase φ G) (f : Fin 3 → P → ℂ)
    (_ : ∀ j, Adm (f j))
    (_ : ∀ ξ₀ ξ₁ ξ₂, f 0 ξ₀ ≠ 0 → f 1 ξ₁ ≠ 0 → f 2 ξ₂ ≠ 0 →
      θ ≤ |wd (G ξ₁ - G ξ₀) (G ξ₂ - G ξ₀)|) (R : ℝ) (_ : 1 ≤ R),
    ∫⁻ x in Metric.closedBall 0 R, ∏ j, ‖Ext volume (Su φ) (f j) x‖ₑ ≤
      C * ENNReal.ofReal (R ^ ε) * ∏ j, l2 (f j) := by
  obtain ⟨N, C, hN, hC⟩ := trilinear_small hθ hθ1 hε
  set T : Finset (Fin 3 → Fin 2 → ℤ) := Fintype.piFinset fun _ ↦ grid N with hT
  refine ⟨T.card * C, fun φ G h f hf hw R hR ↦ ?_⟩
  have mE : ∀ j s, Measurable (Ext volume (Su φ) (pc N s (f j))) := fun j s ↦
    measurable_Ext_pc (measurable_Su h.meas) (hf j) N s
  have hsplit : ∀ x, ∏ j, ‖Ext volume (Su φ) (f j) x‖ₑ ≤
      ∑ s ∈ T, ∏ j, ‖Ext volume (Su φ) (pc N (s j) (f j)) x‖ₑ := by
    intro x
    rw [hT, ← Finset.prod_univ_sum (fun _ : Fin 3 ↦ grid N)
      (fun j s ↦ ‖Ext volume (Su φ) (pc N s (f j)) x‖ₑ)]
    refine Finset.prod_le_prod fun j _ ↦ ?_
    have : Ext volume (Su φ) (f j) x = ∑ s ∈ grid N, Ext volume (Su φ) (pc N s (f j)) x := by
      rw [← Ext_sum _ _ (measurable_Su h.meas) fun s _ ↦ ((hf j).pc N s).integrable]
      simp only [sum_pc hN (hf j).supp]
    rw [this]
    exact eNorm_sum_le _ _
  calc _ ≤ ∫⁻ x in Metric.closedBall 0 R,
        ∑ s ∈ T, ∏ j, ‖Ext volume (Su φ) (pc N (s j) (f j)) x‖ₑ := lintegral_mono hsplit
    _ = ∑ s ∈ T, ∫⁻ x in Metric.closedBall 0 R,
        ∏ j, ‖Ext volume (Su φ) (pc N (s j) (f j)) x‖ₑ :=
        lintegral_finsetSum _ fun s _ ↦ by fun_prop
    _ ≤ ∑ _s ∈ T, C * ENNReal.ofReal (R ^ ε) * ∏ j, l2 (f j) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        refine (hC φ G h (fun j ↦ pc N (s j) (f j)) (fun j ↦ (hf j).pc N _)
          (fun j ξ η h1 h2 ↦ (pc_ne_zero h1).1.trans (pc_ne_zero h2).1.symm)
          (fun ξ₀ ξ₁ ξ₂ h0 h1 h2 ↦ hw _ _ _ (pc_ne_zero h0).2 (pc_ne_zero h1).2 (pc_ne_zero h2).2)
          R hR).trans ?_
        exact mul_le_mul_right (Finset.prod_le_prod fun j _ ↦ l2_mono (norm_pc_le _ _ _)) _
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        push_cast
        ring

/-! ### Planar geometry of narrow families of cells -/

/-- The planar inner product. -/
private def ip (a b : P) : ℝ := a 0 * b 0 + a 1 * b 1

private theorem abs_ip_le {a b : P} {x y : ℝ} (ha : ∀ i, |a i| ≤ x) (hb : ∀ i, |b i| ≤ y) :
    |ip a b| ≤ 2 * x * y := by
  have hx : 0 ≤ x := (abs_nonneg _).trans (ha 0)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (ha 0) (hb 0) (abs_nonneg _) hx
  have h2 := mul_le_mul (ha 1) (hb 1) (abs_nonneg _) hx
  linarith

private theorem norm_sq_le_ip (a : P) : ‖a‖ ^ 2 ≤ ip a a := by
  have h : ∀ i, |a i| ^ 2 ≤ ip a a := by
    simp only [sq_abs, ip]
    exact Fin.forall_fin_two.2 ⟨by nlinarith [sq_nonneg (a 1)], by nlinarith [sq_nonneg (a 0)]⟩
  have hs : 0 ≤ ip a a := (by positivity : (0 : ℝ) ≤ |a 0| ^ 2).trans (h 0)
  have : ‖a‖ ≤ Real.sqrt (ip a a) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦
    Real.le_sqrt_of_sq_le (h i)
  calc ‖a‖ ^ 2 ≤ Real.sqrt (ip a a) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt hs

private theorem ip_self_le (a : P) : ip a a ≤ 2 * ‖a‖ ^ 2 := by
  have := (le_abs_self _).trans (abs_ip_le (abs_coord_le a) (abs_coord_le a))
  linarith

/-- If `u` and `e` are almost parallel while `d` is almost parallel to `u` and almost orthogonal
to `e`, then `d` is small. -/
private theorem small_of_parallel {u d e : P} {q : ℝ} (hq : 0 ≤ q) (hu : 0 < ‖u‖) (he : 0 < ‖e‖)
    (h1 : |ip e d| ≤ 11 * q + 4 / 1000 * ‖e‖ * ‖d‖)
    (h2 : |wd u d| ≤ 46 * q + 2 / 1000 * ‖u‖ * ‖d‖)
    (h3 : |wd u e| ≤ 46 * q + 2 / 1000 * ‖u‖ * ‖e‖)
    (hs : 46 * q ≤ 1 / 1000 * ‖u‖ * ‖e‖) :
    ‖u‖ * ‖e‖ * ‖d‖ ≤ 60 * q * (‖u‖ + ‖e‖) := by
  set U := ‖u‖
  set E := ‖e‖
  set D := ‖d‖
  have hD : 0 ≤ D := norm_nonneg _
  have hUE : 0 < U * E := mul_pos hu he
  have h3' : |wd u e| ≤ 3 / 1000 * (U * E) := h3.trans (by nlinarith)
  have iu := norm_sq_le_ip u
  have ie := norm_sq_le_ip e
  have id := norm_sq_le_ip d
  have iu' := ip_self_le u
  have k1 : ip u e ^ 2 + wd u e ^ 2 = ip u u * ip e e := by simp only [ip, wd]; ring
  have k2 : ip u d ^ 2 + wd u d ^ 2 = ip u u * ip d d := by simp only [ip, wd]; ring
  have k3 : ip u u * ip e d = ip u e * ip u d + wd u e * wd u d := by simp only [ip, wd]; ring
  have a1 : 99 / 100 * (U * E) ≤ |ip u e| := by
    refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
    rw [sq_abs]
    have b1 : (U * E) ^ 2 ≤ ip u u * ip e e := by
      rw [mul_pow]
      exact mul_le_mul iu ie (sq_nonneg _) ((sq_nonneg _).trans iu)
    have b2 : wd u e ^ 2 ≤ (3 / 1000 * (U * E)) ^ 2 := by
      rw [← sq_abs]
      gcongr
    nlinarith [sq_nonneg (U * E)]
  have a2 : |ip u e| * |ip u d| ≤ 2 * U ^ 2 * (11 * q + 4 / 1000 * E * D) +
      3 / 1000 * (U * E) * (46 * q + 2 / 1000 * U * D) := by
    rw [← abs_mul]
    have : ip u e * ip u d = ip u u * ip e d - wd u e * wd u d := by linarith
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine add_le_add ?_ ?_
    · refine mul_le_mul ?_ h1 (abs_nonneg _) (by positivity)
      rw [abs_of_nonneg ((sq_nonneg _).trans iu)]
      exact iu'
    · exact mul_le_mul h3' h2 (abs_nonneg _) (by positivity)
  have a3 : 99 / 100 * (U * E) * |ip u d| ≤ 2 * U ^ 2 * (11 * q + 4 / 1000 * E * D) +
      3 / 1000 * (U * E) * (46 * q + 2 / 1000 * U * D) :=
    (mul_le_mul_of_nonneg_right a1 (abs_nonneg _)).trans a2
  have a4 : U * D ≤ |ip u d| + |wd u d| := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have b1 : (U * D) ^ 2 ≤ ip u u * ip d d := by
      rw [mul_pow]
      exact mul_le_mul iu id (sq_nonneg _) ((sq_nonneg _).trans iu)
    nlinarith [sq_abs (ip u d), sq_abs (wd u d), mul_nonneg (abs_nonneg (ip u d))
      (abs_nonneg (wd u d))]
  -- multiply the last bound by `99 / 100 * (U * E)` and cancel one factor of `U`
  have a5 : 99 / 100 * (U * E) * (U * D) ≤ 2 * U ^ 2 * (11 * q + 4 / 1000 * E * D) +
      3 / 1000 * (U * E) * (46 * q + 2 / 1000 * U * D) +
        99 / 100 * (U * E) * (46 * q + 2 / 1000 * U * D) := by
    have := mul_le_mul_of_nonneg_left (a4.trans (add_le_add_right h2 _))
      (by positivity : 0 ≤ 99 / 100 * (U * E))
    linarith
  have a6 : U * (99 / 100 * (E * U * D)) ≤ U * (2 * U * (11 * q + 4 / 1000 * E * D) +
      3 / 1000 * E * (46 * q + 2 / 1000 * U * D) +
        99 / 100 * E * (46 * q + 2 / 1000 * U * D)) := by linarith
  have a7 := le_of_mul_le_mul_left a6 hu
  have p1 : 0 ≤ U * E * D := by positivity
  have p2 : 0 ≤ q * U := by positivity
  have p3 : 0 ≤ q * E := by positivity
  nlinarith

/-- For positive `n`, the lower-left corner of a cell of side `1 / n`. -/
private def pt (n : ℕ) (m : Fin 2 → ℤ) : P := fun i ↦ (m i : ℝ) * (n : ℝ)⁻¹

private theorem pt_mem {n : ℕ} (hn : 0 < n) {m : Fin 2 → ℤ} (hm : m ∈ grid n) : pt n m ∈ Q0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [grid, Fintype.mem_piFinset] at hm
  intro i
  have h := Finset.mem_Ico.1 (hm i)
  have h1 : (0 : ℝ) ≤ m i := by exact_mod_cast h.1
  have h2 : (m i : ℝ) < n := by exact_mod_cast h.2
  refine ⟨mul_nonneg h1 (by positivity), ?_⟩
  rw [pt, ← div_eq_mul_inv, div_lt_one hn']
  exact h2

private theorem cell_pt {n : ℕ} (hn : 0 < n) (m : Fin 2 → ℤ) : cell n (pt n m) = m := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  ext i
  rw [cell, pt, mul_comm, mul_assoc, inv_mul_cancel₀ hn', mul_one, Int.floor_intCast]

private theorem far_of_not_near {K : ℕ} (hK : 0 < K) {ξ η : P}
    (h : ¬ nearc 1 (cell K ξ) (cell K η)) : (K : ℝ)⁻¹ ≤ ‖ξ - η‖ := by
  unfold nearc at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  refine le_trans ?_ ((cell_far hK ξ η i).trans (abs_coord_le (ξ - η) i))
  have : ((2 : ℤ)) ≤ |cell K ξ i - cell K η i| := hi
  have h' : (2 : ℝ) ≤ |(cell K ξ i : ℝ) - cell K η i| := by exact_mod_cast this
  exact le_mul_of_one_le_left (by positivity) (by linarith)

private theorem near_of_close {n : ℕ} (hn : 0 < n) {ξ η : P} {B : ℝ} {D : ℕ} (hD : B + 1 ≤ D)
    (h : ‖ξ - η‖ ≤ B * (n : ℝ)⁻¹) : nearc D (cell n ξ) (cell n η) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro i
  have h1 := ((cell_far hn ξ η i).trans (abs_coord_le (ξ - η) i)).trans h
  have h2 := le_of_mul_le_mul_right h1 (inv_pos.2 hn')
  have h3 : |(cell n ξ i : ℝ) - cell n η i| ≤ D := by linarith
  exact_mod_cast h3

private theorem Phase.grad_lower {φ : P → ℝ} {G : P → P} (h : Phase φ G) {ξ η : P} (h1 : ξ ∈ Q0)
    (h2 : η ∈ Q0) : 999 / 1000 * ‖ξ - η‖ ≤ ‖G ξ - G η‖ := by
  have : ‖ξ - η‖ ≤ ‖G ξ - G η‖ + 1 / 1000 * ‖ξ - η‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have a := abs_le.1 (h.lip ξ h1 η h2 i)
    have b := abs_le.1 (abs_coord_le (G ξ - G η) i)
    rw [Pi.sub_apply] at b
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  linarith

private theorem Phase.grad_upper {φ : P → ℝ} {G : P → P} (h : Phase φ G) {ξ η : P} (h1 : ξ ∈ Q0)
    (h2 : η ∈ Q0) : ‖G ξ - G η‖ ≤ 1001 / 1000 * ‖ξ - η‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ h.grad_sub h1 h2 i

/-- A family of cells whose gradients are almost collinear, with two of them well separated,
occupies few cells. -/
private theorem strip_card {φ : P → ℝ} {G : P → P} (h : Phase φ G) {K1 K : ℕ} (hK1 : 0 < K1)
    (hK : 0 < K) {S : Finset (Fin 2 → ℤ)} (hS : S ⊆ grid K) {p1 p2 : P} (hp1 : p1 ∈ Q0)
    (hp2 : p2 ∈ Q0) (hsep : (K1 : ℝ)⁻¹ ≤ ‖p2 - p1‖)
    (hw : ∀ m ∈ S, |wd (G p2 - G p1) (G (pt K m) - G p1)| ≤ 20 * (K : ℝ)⁻¹) :
    S.card ≤ (90 * K1) * K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1' : (0 : ℝ) < K1 := by exact_mod_cast hK1
  set u := G p2 - G p1 with hu
  have hU : 999 / 1000 * (K1 : ℝ)⁻¹ ≤ ‖u‖ :=
    (mul_le_mul_of_nonneg_left hsep (by norm_num)).trans (h.grad_lower hp2 hp1)
  have hU0 : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) hU
  -- a coordinate in which `u` is large
  obtain ⟨i, hi⟩ : ∃ i, |u i| = ‖u‖ := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2)) (fun i ↦ |u i|)
      Finset.univ_nonempty
    exact ⟨i, le_antisymm (abs_coord_le u i) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2
      fun j ↦ hi j (Finset.mem_univ j))⟩
  have hother : ∀ j, |u j| ≤ ‖u‖ := abs_coord_le u
  -- indices in one row are close
  have row : ∀ m ∈ S, ∀ m' ∈ S, m i = m' i → |m (1 - i) - m' (1 - i)| ≤ ((42 * K1 : ℕ) : ℤ) := by
    intro m hm m' hm' hrow
    have w1 := abs_le.1 (hw m hm)
    have w2 := abs_le.1 (hw m' hm')
    have hq := pt_mem hK (hS hm)
    have hq' := pt_mem hK (hS hm')
    set t := pt K m (1 - i) - pt K m' (1 - i) with ht
    have hnt : ‖pt K m - pt K m'‖ = |t| := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j ↦ ?_)
        (abs_coord_le (pt K m - pt K m') (1 - i))
      have : j = i ∨ j = 1 - i := by
        fin_cases i <;> fin_cases j <;> simp
      rcases this with rfl | rfl
      · simp [pt, hrow]
      · rfl
    have l0 := h.lip _ hq _ hq' i
    have l1 := h.lip _ hq _ hq' (1 - i)
    rw [hnt] at l0 l1
    have hz : pt K m i - pt K m' i = 0 := by simp [pt, hrow]
    rw [hz, sub_zero] at l0
    set x := G (pt K m) i - G (pt K m') i with hx
    set y := G (pt K m) (1 - i) - G (pt K m') (1 - i) with hy
    have key : |u i * y - u (1 - i) * x| ≤ 40 * (K : ℝ)⁻¹ := by
      have : |u i * y - u (1 - i) * x| =
          |wd u (G (pt K m) - G p1) - wd u (G (pt K m') - G p1)| := by
        fin_cases i
        · congr 1
          simp [wd, hx, hy]
          ring
        · rw [← abs_neg]
          congr 1
          simp [wd, hx, hy]
          ring
      rw [this, abs_le]
      constructor <;> linarith
    have b1 : |u (1 - i) * x| ≤ ‖u‖ * (1 / 1000 * |t|) := by
      rw [abs_mul]
      exact mul_le_mul (hother _) l0 (abs_nonneg _) hU0.le
    have b2 : ‖u‖ * (999 / 1000 * |t|) ≤ |u i * y| := by
      rw [abs_mul, hi]
      refine mul_le_mul_of_nonneg_left ?_ hU0.le
      have l2 := abs_sub_abs_le_abs_sub t y
      have l3 : |t - y| ≤ 1 / 1000 * |t| := by
        rw [abs_sub_comm]
        exact l1
      linarith
    have b3 := abs_sub_abs_le_abs_sub (u i * y) (u (1 - i) * x)
    have b4 : ‖u‖ * |t| ≤ 41 * (K : ℝ)⁻¹ := by
      have : 0 ≤ ‖u‖ * |t| := by positivity
      nlinarith [inv_pos.2 hK']
    have b5 : |t| ≤ 42 * K1 * (K : ℝ)⁻¹ := by
      have c1 : 999 / 1000 * (K1 : ℝ)⁻¹ * |t| ≤ 41 * (K : ℝ)⁻¹ :=
        (mul_le_mul_of_nonneg_right hU (abs_nonneg _)).trans b4
      have c2 : |t| = K1 * ((K1 : ℝ)⁻¹ * |t|) := by field_simp
      rw [c2]
      have c3 : (K1 : ℝ)⁻¹ * |t| ≤ 42 * (K : ℝ)⁻¹ := by nlinarith [inv_pos.2 hK']
      calc (K1 : ℝ) * ((K1 : ℝ)⁻¹ * |t|) ≤ K1 * (42 * (K : ℝ)⁻¹) := by gcongr
        _ = _ := by ring
    have b6 : t = ((m (1 - i) : ℝ) - m' (1 - i)) * (K : ℝ)⁻¹ := by
      rw [ht]
      simp only [pt]
      ring
    rw [b6, abs_mul, abs_of_pos (inv_pos.2 hK')] at b5
    have b7 := le_of_mul_le_mul_right b5 (inv_pos.2 hK')
    have : |(m (1 - i) : ℝ) - m' (1 - i)| ≤ ((42 * K1 : ℕ) : ℝ) := by
      push_cast
      exact b7
    exact_mod_cast this
  have himg : (S.image fun m ↦ m i).card ≤ K := by
    have : S.image (fun m ↦ m i) ⊆ Finset.Ico 0 (K : ℤ) := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
      exact Fintype.mem_piFinset.1 (hS hm) i
    refine (Finset.card_le_card this).trans (le_of_eq ?_)
    simp
  have hfib : ∀ b ∈ S.image fun m ↦ m i, (S.filter fun m ↦ m i = b).card ≤ 90 * K1 := by
    intro b hb
    obtain ⟨m0, hm0, rfl⟩ := Finset.mem_image.1 hb
    have hinj : Set.InjOn (fun m : Fin 2 → ℤ ↦ m (1 - i)) (S.filter fun m ↦ m i = m0 i) := by
      intro m hm m' hm' hmm
      have e1 := (Finset.mem_filter.1 hm).2
      have e2 := (Finset.mem_filter.1 hm').2
      ext j
      have : j = i ∨ j = 1 - i := by
        fin_cases i <;> fin_cases j <;> simp
      rcases this with rfl | rfl
      · exact e1.trans e2.symm
      · exact hmm
    rw [← Finset.card_image_of_injOn hinj]
    have hsub : (S.filter fun m ↦ m i = m0 i).image (fun m ↦ m (1 - i)) ⊆
        Finset.Icc (m0 (1 - i) - (42 * K1 : ℕ)) (m0 (1 - i) + (42 * K1 : ℕ)) := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
      have hm' := Finset.mem_filter.1 hm
      have := abs_le.1 (row m hm'.1 m0 hm0 hm'.2)
      rw [Finset.mem_Icc]
      constructor <;> linarith [this.1, this.2]
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Icc]
    omega
  calc S.card ≤ (90 * K1) * (S.image fun m ↦ m i).card :=
        Finset.card_le_mul_card_image S _ hfib
    _ ≤ _ := Nat.mul_le_mul_left _ himg

private theorem sq_near {x y q : ℝ} (hx : 0 ≤ x) (hy1 : y ≤ 1) (h : x ≤ y + q)
    (hq : 0 ≤ q) (hq1 : q ≤ 1 / 50000) : x ^ 2 ≤ y ^ 2 + 3 * q := by
  have h1 : x ^ 2 ≤ (y + q) ^ 2 := pow_le_pow_left₀ hx h 2
  have h2 : y * q ≤ q := mul_le_of_le_one_left hq hy1
  have h3 : q * q ≤ 1 / 50000 * q := mul_le_mul_of_nonneg_right hq1 hq
  linarith only [h1, h2, h3, hq]

/-- The inner product bound behind biorthogonality. -/
private theorem biorth_ip {φ : P → ℝ} {G : P → P} (h : Phase φ G) {q : ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1 / 50000) {ξ₁ ξ₂ ξ₃ ξ₄ : P} (h1 : ξ₁ ∈ Q0) (h2 : ξ₂ ∈ Q0) (h3 : ξ₃ ∈ Q0)
    (h4 : ξ₄ ∈ Q0) (hδ : ∀ i, |(ξ₁ - ξ₃) i - (ξ₄ - ξ₂) i| ≤ q)
    (hφ : |φ ξ₁ + φ ξ₂ - (φ ξ₃ + φ ξ₄)| ≤ q) (hd'd : ‖ξ₄ - ξ₂‖ ≤ ‖ξ₁ - ξ₃‖ + q) :
    |ip (ξ₃ - ξ₂) (ξ₁ - ξ₃)| ≤ 11 * q + 4 / 1000 * ‖ξ₃ - ξ₂‖ * ‖ξ₁ - ξ₃‖ := by
  set d := ξ₁ - ξ₃ with hdd
  set d' := ξ₄ - ξ₂ with hdd'
  set e := ξ₃ - ξ₂ with hee
  have nd1 : ‖d‖ ≤ 1 := norm_sub_le_one h1 h3
  have nd1' : ‖d'‖ ≤ 1 := norm_sub_le_one h4 h2
  have ne1 : ‖e‖ ≤ 1 := norm_sub_le_one h3 h2
  have nd0 := norm_nonneg d
  have ne0 := norm_nonneg e
  have nd0' := norm_nonneg d'
  have t13 := abs_le.1 (h.tay ξ₁ h1 ξ₃ h3)
  have t42 := abs_le.1 (h.tay ξ₄ h4 ξ₂ h2)
  have t14 := abs_le.1 (h.tay ξ₁ h1 ξ₄ h4)
  have t32 := abs_le.1 (h.tay ξ₃ h3 ξ₂ h2)
  have hφ' := abs_le.1 hφ
  have ed : ∀ i, ξ₁ i - ξ₃ i = d i := fun i ↦ rfl
  have ed' : ∀ i, ξ₄ i - ξ₂ i = d' i := fun i ↦ rfl
  have ee : ∀ i, ξ₃ i - ξ₂ i = e i := fun i ↦ rfl
  have e14 : ∀ i, ξ₁ i - ξ₄ i = e i + (d i - d' i) := fun i ↦ by
    simp only [hdd, hdd', hee, Pi.sub_apply]
    ring
  have n14 : ‖ξ₁ - ξ₄‖ ≤ ‖e‖ + q := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have a := abs_le.1 (hδ i)
    have b := abs_le.1 (abs_coord_le e i)
    rw [Pi.sub_apply, e14, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [ed, ed] at t13
  rw [ed', ed'] at t42
  rw [e14, e14] at t14
  rw [ee, ee] at t32
  have g2 := fun i ↦ h.grad_le h2 i
  have g4 := fun i ↦ h.grad_le h4 i
  have ab : ∀ {a b : P} {x y : ℝ}, (∀ i, |a i| ≤ x) → (∀ i, |b i| ≤ y) →
      -(2 * x * y) ≤ ip a b ∧ ip a b ≤ 2 * x * y := fun ha hb ↦ abs_le.1 (abs_ip_le ha hb)
  have A : |ip e d| ≤ 11 * q + 2 / 1000 * ‖d‖ ^ 2 + 2 / 1000 * ‖e‖ * ‖d‖ := by
    have c1 := ab (b := fun i ↦ d i - d' i) g2 hδ
    have c2 := ab (a := fun i ↦ d i - d' i) (b := fun i ↦ d i + d' i) hδ
      (fun i ↦ (abs_add_le (d i) (d' i)).trans (add_le_add
        ((abs_coord_le d i).trans nd1) ((abs_coord_le d' i).trans nd1')))
    have c3 := ab (a := fun i ↦ G ξ₃ i - G ξ₂ i - e i) (fun i ↦ h.lip ξ₃ h3 ξ₂ h2 i)
      (abs_coord_le d)
    have c4 := sq_near nd0' nd1 hd'd hq.le hq1
    simp only [ip] at c1 c2 c3 ⊢
    rw [abs_le]
    constructor
    · linarith only [t13.1, t42.2, hφ'.1, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4, hq, t13.2, t42.1,
        hφ'.2]
    · linarith only [t13.1, t42.2, hφ'.1, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4, hq, t13.2, t42.1,
        hφ'.2]
  have B : |ip e d| ≤ 11 * q + 2 / 1000 * ‖e‖ ^ 2 + 2 / 1000 * ‖e‖ * ‖d‖ := by
    have c1 := ab (b := fun i ↦ d i - d' i) g4 hδ
    have c2 := ab (a := fun i ↦ d i - d' i) hδ (abs_coord_le e)
    have c5 := ab (a := fun i ↦ d i - d' i) (b := fun i ↦ d i - d' i) hδ hδ
    have c3 := ab (a := fun i ↦ G ξ₄ i - G ξ₂ i - d' i) (fun i ↦ h.lip ξ₄ h4 ξ₂ h2 i)
      (abs_coord_le e)
    have c4 := sq_near (norm_nonneg (ξ₁ - ξ₄)) ne1 n14 hq.le hq1
    have c6 : q * ‖e‖ ≤ q := mul_le_of_le_one_right hq.le ne1
    have c8 : ‖d'‖ * ‖e‖ ≤ ‖e‖ * ‖d‖ + q := by
      have := mul_le_mul_of_nonneg_right hd'd ne0
      linarith only [this, c6]
    have c7 : q * q ≤ 1 / 50000 * q := mul_le_mul_of_nonneg_right hq1 hq.le
    simp only [ip] at c1 c2 c3 c5 ⊢
    rw [abs_le]
    constructor
    · linarith only [t14.1, t14.2, t32.1, t32.2, hφ'.1, hφ'.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2,
        c4, c5.1, c5.2, c6, c7, c8, hq]
    · linarith only [t14.1, t14.2, t32.1, t32.2, hφ'.1, hφ'.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2,
        c4, c5.1, c5.2, c6, c7, c8, hq]
  rcases le_total ‖d‖ ‖e‖ with hle | hle
  · have := mul_le_mul_of_nonneg_right hle nd0
    refine A.trans ?_
    linarith
  · have := mul_le_mul_of_nonneg_right hle ne0
    refine B.trans ?_
    linarith

private theorem wd_transfer {φ : P → ℝ} {G : P → P} (h : Phase φ G) {q : ℝ} {u ξ η : P}
    (h1 : ξ ∈ Q0)
    (h2 : η ∈ Q0) (w : |wd u (G ξ - G η)| ≤ 46 * q) :
    |wd u (ξ - η)| ≤ 46 * q + 2 / 1000 * ‖u‖ * ‖ξ - η‖ := by
  have c := abs_le.1 (abs_wd_le (a := u) (b := fun i ↦ G ξ i - G η i - (ξ i - η i))
    (abs_coord_le u) (fun i ↦ h.lip ξ h1 η h2 i))
  have w' := abs_le.1 w
  simp only [wd, Pi.sub_apply] at c w' ⊢
  rw [abs_le]
  constructor <;> linarith

/-- Biorthogonality for a narrow bilinear family. -/
private theorem biorth {φ : P → ℝ} {G : P → P} (h : Phase φ G) {K1 : ℕ} {q : ℝ} (hK1 : 0 < K1)
    (hq : 0 < q) (hqK : 50000 * q * K1 ^ 2 ≤ 1) {u ξ₁ ξ₂ ξ₃ ξ₄ : P} (h1 : ξ₁ ∈ Q0) (h2 : ξ₂ ∈ Q0)
    (h3 : ξ₃ ∈ Q0) (h4 : ξ₄ ∈ Q0) (hu : 999 / 1000 * (K1 : ℝ)⁻¹ ≤ ‖u‖)
    (hsep : (K1 : ℝ)⁻¹ ≤ ‖ξ₃ - ξ₂‖) (w1 : |wd u (G ξ₁ - G ξ₃)| ≤ 46 * q)
    (w2 : |wd u (G ξ₃ - G ξ₂)| ≤ 46 * q)
    (hd : ∀ k, |Su φ ξ₁ k + Su φ ξ₂ k - (Su φ ξ₃ k + Su φ ξ₄ k)| < q) :
    ‖ξ₁ - ξ₃‖ ≤ 130 * K1 * q ∧ ‖ξ₂ - ξ₄‖ ≤ (130 * K1 + 1) * q := by
  have hK1' : (0 : ℝ) < K1 := by exact_mod_cast hK1
  have hq1 : q ≤ 1 / 50000 := by
    have : (1 : ℝ) ≤ (K1 : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hK1)
    nlinarith
  have hδ : ∀ i, |(ξ₁ - ξ₃) i - (ξ₄ - ξ₂) i| ≤ q := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine le_trans (le_of_eq ?_) (hd 0).le
      congr 1
      simp only [Su, Matrix.cons_val_zero, Pi.sub_apply]
      ring
    · refine le_trans (le_of_eq ?_) (hd 1).le
      congr 1
      simp only [Su, Matrix.cons_val_one, Pi.sub_apply, Matrix.cons_val_zero]
      ring
  have hd'd : ‖ξ₄ - ξ₂‖ ≤ ‖ξ₁ - ξ₃‖ + q := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have a := abs_le.1 (hδ i)
    have b := abs_le.1 (abs_coord_le (ξ₁ - ξ₃) i)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have C := biorth_ip h hq hq1 h1 h2 h3 h4 hδ (hd 2).le hd'd
  have D1 := wd_transfer h h1 h3 w1
  have D2 := wd_transfer h h3 h2 w2
  set d := ξ₁ - ξ₃
  set e := ξ₃ - ξ₂
  have hU0 : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) hu
  have hE0 : 0 < ‖e‖ := lt_of_lt_of_le (by positivity) hsep
  have hUE : 999 / 1000 * ((K1 : ℝ)⁻¹ * (K1 : ℝ)⁻¹) ≤ ‖u‖ * ‖e‖ := by
    have := mul_le_mul hu hsep (by positivity) hU0.le
    linarith
  have hq2 : 50000 * q ≤ (K1 : ℝ)⁻¹ * (K1 : ℝ)⁻¹ := by
    rw [← mul_inv, ← one_div, le_div_iff₀ (by positivity)]
    linarith
  have fin := small_of_parallel hq.le hU0 hE0 C D1 D2 (by nlinarith)
  have hfin : ‖d‖ ≤ 130 * K1 * q := by
    have s1 : ‖d‖ ≤ 60 * q * (1 / ‖e‖ + 1 / ‖u‖) := by
      have : 60 * q * (1 / ‖e‖ + 1 / ‖u‖) = 60 * q * (‖u‖ + ‖e‖) / (‖u‖ * ‖e‖) := by
        field_simp
      rw [this, le_div_iff₀ (mul_pos hU0 hE0)]
      linarith
    have s2 : 1 / ‖e‖ ≤ K1 := by
      rw [div_le_iff₀ hE0]
      have := mul_le_mul_of_nonneg_left hsep hK1'.le
      rwa [mul_inv_cancel₀ hK1'.ne'] at this
    have s3 : 1 / ‖u‖ ≤ 1002 / 1000 * K1 := by
      rw [div_le_iff₀ hU0]
      have := mul_le_mul_of_nonneg_left hu hK1'.le
      have e1 : (K1 : ℝ) * (999 / 1000 * (K1 : ℝ)⁻¹) = 999 / 1000 := by field_simp
      linarith
    refine s1.trans ?_
    have : 60 * q * (1 / ‖e‖ + 1 / ‖u‖) ≤ 60 * q * (K1 + 1002 / 1000 * K1) := by gcongr
    nlinarith [mul_pos hq hK1']
  refine ⟨hfin, ?_⟩
  rw [norm_sub_rev]
  linarith

/-! ### Local averages at scale `K` -/

/-- The weighted integral of the extension magnitude over space at scale `K` centred at `a`. -/
private def ca (K : ℕ) (φ : P → ℝ) (f : P → ℂ) (a : V) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (K : ℝ)⁻¹ ^ 3 * ww ((K : ℝ)⁻¹ • v) * ‖Ext volume (Su φ) f (a + v)‖ₑ

private theorem lintegral_kernel {K : ℕ} (hK : 0 < K) :
    ∫⁻ v, ENNReal.ofReal (K : ℝ)⁻¹ ^ 3 * ww ((K : ℝ)⁻¹ • v) = ENNReal.ofReal Real.pi ^ 3 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [lintegral_const_mul _ (by fun_prop), lintegral_ww hK', ENNReal.ofReal_mul Real.pi_pos.le]
  calc _ = (ENNReal.ofReal (K : ℝ)⁻¹ * ENNReal.ofReal K) ^ 3 * ENNReal.ofReal Real.pi ^ 3 := by ring
    _ = _ := by rw [ofReal_inv_mul hK', one_pow, one_mul]

private theorem measurable_Ext_adm {φ : P → ℝ} (hφ : Measurable φ) {f : P → ℂ} (hf : Adm f) :
    Measurable (Ext volume (Su φ) f) :=
  (continuous_Ext (measurable_Su hφ) hf.integrable).measurable

private theorem ca_le {K : ℕ} (hK : 0 < K) (φ : P → ℝ) (f : P → ℂ) (a : V) :
    ca K φ f a ≤ ENNReal.ofReal Real.pi ^ 3 * ∫⁻ ξ, ‖f ξ‖ₑ := by
  rw [← lintegral_kernel hK, ← lintegral_mul_const _ (by fun_prop)]
  exact lintegral_mono fun v ↦ mul_le_mul_right (enorm_Ext_le _ _ _ _) _

private theorem ca_ne_top {K : ℕ} (hK : 0 < K) (φ : P → ℝ) {f : P → ℂ} (hf : Adm f) (a : V) :
    ca K φ f a ≠ ⊤ :=
  ((ca_le hK φ f a).trans_lt (ENNReal.mul_lt_top (by finiteness) hf.lintegral_lt_top)).ne

private theorem measurable_ca (K : ℕ) {φ : P → ℝ} (hφ : Measurable φ) {f : P → ℂ} (hf : Adm f) :
    Measurable (ca K φ f) := by
  have := measurable_Ext_adm hφ hf
  exact Measurable.lintegral_prod_right' (f := fun p : V × V ↦ ENNReal.ofReal (K : ℝ)⁻¹ ^ 3 *
    ww ((K : ℝ)⁻¹ • p.2) * ‖Ext volume (Su φ) f (p.1 + p.2)‖ₑ) (by fun_prop)

private theorem ca_rpow_le {K : ℕ} (hK : 0 < K) {φ : P → ℝ} (hφ : Measurable φ) {f : P → ℂ}
    (hf : Adm f)
    (a : V) : ca K φ f a ^ (7 / 2 : ℝ) ≤ (ENNReal.ofReal Real.pi ^ 3) ^ (5 / 2 : ℝ) *
      ∫⁻ v, ENNReal.ofReal (K : ℝ)⁻¹ ^ 3 * ww ((K : ℝ)⁻¹ • v) *
        ‖Ext volume (Su φ) f (a + v)‖ₑ ^ (7 / 2 : ℝ) := by
  have := measurable_Ext_adm hφ hf
  have h := jensen_weight (μ := (volume : Measure V)) (q := 7 / 2) (by norm_num)
    (a := fun v ↦ ENNReal.ofReal (K : ℝ)⁻¹ ^ 3 * ww ((K : ℝ)⁻¹ • v))
    (b := fun v ↦ ‖Ext volume (Su φ) f (a + v)‖ₑ) (by fun_prop) (by fun_prop)
  rw [lintegral_kernel hK] at h
  norm_num at h
  norm_num
  exact h

/-- Pointwise control of an extension by its local average. -/
private theorem loc_const : ∃ C : ℝ≥0, ∀ (K : ℕ) (_ : 0 < K) (φ : P → ℝ) (G : P → P) (_ : Phase φ G)
    (f : P → ℂ) (_ : Adm f) (_ : ∀ ξ η, f ξ ≠ 0 → f η ≠ 0 → cell K ξ = cell K η) (a y : V),
    ‖Ext volume (Su φ) f (a + y)‖ₑ ≤ C * pw ((K : ℝ)⁻¹ • y) * ca K φ f a := by
  obtain ⟨C, hC⟩ := exists_local_cube
  refine ⟨C * 1000, fun K hK φ G h f hf hcell a y ↦ ?_⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hm := measurable_Ext_adm h.meas hf
  have hθ : ∃ θ : V, ∀ ξ, f ξ ≠ 0 → ∀ j, |Su φ ξ j - θ j| ≤ ((K : ℝ) / 10)⁻¹ := by
    by_cases h0 : ∃ ξ, f ξ ≠ 0
    · obtain ⟨η, hη⟩ := h0
      refine ⟨Su φ η, fun ξ hξ j ↦ ?_⟩
      have hd := cell_close_norm hK (hcell ξ η hξ hη)
      have q1 := hf.mem hξ
      have q2 := hf.mem hη
      have n1 := norm_sub_le_one q1 q2
      have n0 := norm_nonneg (ξ - η)
      have e10 : ((K : ℝ) / 10)⁻¹ = 10 * (K : ℝ)⁻¹ := by field_simp
      rw [e10]
      have c0 := abs_coord_le (ξ - η) 0
      have c1 := abs_coord_le (ξ - η) 1
      have hp : |φ ξ - φ η| ≤ 6 * ‖ξ - η‖ := by
        have s := abs_le.1 (h.sub_grad q1 q2 q2)
        rw [sub_self, norm_zero, mul_zero, zero_add] at s
        have g0 : |G η 0 * (ξ 0 - η 0)| ≤ 2 * ‖ξ - η‖ := by
          rw [abs_mul]
          exact mul_le_mul (h.grad_le q2 0) c0 (abs_nonneg _) zero_le_two
        have g1 : |G η 1 * (ξ 1 - η 1)| ≤ 2 * ‖ξ - η‖ := by
          rw [abs_mul]
          exact mul_le_mul (h.grad_le q2 1) c1 (abs_nonneg _) zero_le_two
        have g0' := abs_le.1 g0
        have g1' := abs_le.1 g1
        have sq : 2 * ‖ξ - η‖ * ‖ξ - η‖ ≤ 2 * ‖ξ - η‖ := by nlinarith
        rw [abs_le]
        constructor <;> linarith
      have hi := inv_pos.2 hK'
      fin_cases j
      · exact c0.trans (by linarith)
      · exact c1.trans (by linarith)
      · exact hp.trans (by linarith)
    · push Not at h0
      exact ⟨0, fun ξ hξ ↦ absurd (h0 ξ) hξ⟩
  obtain ⟨θ, hθ⟩ := hθ
  have h1 := hC volume (Su φ) f (measurable_Su h.meas) hf.integrable ((K : ℝ) / 10) θ
    (by positivity) hθ (a + y)
  refine h1.trans ?_
  have e1 : ENNReal.ofReal ((K : ℝ) / 10)⁻¹ ^ 3 = 1000 * ENNReal.ofReal (K : ℝ)⁻¹ ^ 3 := by
    have : ((K : ℝ) / 10)⁻¹ = 10 * (K : ℝ)⁻¹ := by field_simp
    rw [this, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_pow]
    norm_num
  have e2 : ∫⁻ v, ww (((K : ℝ) / 10)⁻¹ • v) * ‖Ext volume (Su φ) f (a + y + v)‖ₑ ≤
      ∫⁻ v, pw ((K : ℝ)⁻¹ • y) * (ww ((K : ℝ)⁻¹ • v) * ‖Ext volume (Su φ) f (a + v)‖ₑ) := by
    rw [lintegral_shift (fun v ↦ pw ((K : ℝ)⁻¹ • y) * (ww ((K : ℝ)⁻¹ • v) *
      ‖Ext volume (Su φ) f (a + v)‖ₑ)) y]
    refine lintegral_mono fun v ↦ ?_
    have a1 : ww (((K : ℝ) / 10)⁻¹ • v) ≤ ww ((K : ℝ)⁻¹ • v) := by
      refine Finset.prod_le_prod fun i _ ↦ ENNReal.ofReal_le_ofReal
        (one_div_le_one_div_of_le (by positivity) ?_)
      have : (((K : ℝ) / 10)⁻¹ • v) i = 10 * ((K : ℝ)⁻¹ • v) i := by
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [this]
      nlinarith [sq_nonneg (((K : ℝ)⁻¹ • v) i)]
    have a2 := ww_shift ((K : ℝ)⁻¹ • v) ((K : ℝ)⁻¹ • y)
    rw [← smul_add] at a2
    have e3 : a + y + v = a + (v + y) := by abel
    rw [e3, ← mul_assoc]
    exact mul_le_mul_left (a1.trans a2) _
  rw [e1]
  refine (mul_le_mul_right e2 _).trans (le_of_eq ?_)
  rw [lintegral_const_mul _ (by fun_prop), ca]
  simp only [mul_assoc]
  rw [lintegral_const_mul _ (by fun_prop)]
  push_cast
  ring

/-! ### The narrow bilinear estimate in `L²` -/

private theorem Ext_prod {φ : P → ℝ} (f g : P → ℂ) (x : V) :
    Ext ((volume : Measure P).prod volume) (fun p : P × P ↦ Su φ p.1 + Su φ p.2)
      (fun p ↦ f p.1 * g p.2) x = Ext volume (Su φ) f x * Ext volume (Su φ) g x := by
  simp only [Ext]
  rw [← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  have : dot x (Su φ p.1 + Su φ p.2) = dot x (Su φ p.1) + dot x (Su φ p.2) := by
    simp [dot, mul_add, Finset.sum_add_distrib]
  simp only [this, ee_add]
  ring

private theorem pw_mul_ww (y : V) : pw y * ww y = 8 := by
  rw [pw, ww, ← Finset.prod_mul_distrib]
  have : ∀ i, ENNReal.ofReal (2 * (1 + y i ^ 2)) * om (y i) = 2 := by
    intro i
    rw [om, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat]
    congr 1
    field_simp
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The integral of a product of four local pieces against the band-limited weight. -/
private theorem quad_piece : ∃ C : ℝ≥0, ∀ (K : ℕ) (_ : 0 < K) (φ : P → ℝ) (G : P → P)
    (_ : Phase φ G)
    (f g : P → ℂ) (_ : Adm f) (_ : Adm g)
    (_ : ∀ ξ η, f ξ ≠ 0 → f η ≠ 0 → cell K ξ = cell K η)
    (_ : ∀ ξ η, g ξ ≠ 0 → g η ≠ 0 → cell K ξ = cell K η) (a : V),
    ∫⁻ x, ‖Ext volume (Su φ) f x * Ext volume (Su φ) g x‖ₑ ^ 2 *
        ENNReal.ofReal (Hw ((K : ℝ)⁻¹ • (x - a))) ≤
      C * ENNReal.ofReal (K : ℝ) ^ 3 * (ca K φ f a ^ 2 * ca K φ g a ^ 2) := by
  obtain ⟨C1, hC1⟩ := loc_const
  obtain ⟨C2, hC2⟩ := Hw_neg_le
  refine ⟨C1 ^ 4 * C2 * 4096 * Real.pi.toNNReal ^ 3, fun K hK φ G h f g hf hg hcf hcg a ↦ ?_⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [lintegral_shift _ a]
  simp only [add_sub_cancel_right]
  calc _ ≤ ∫⁻ x, C1 ^ 4 * C2 * 4096 * (ca K φ f a ^ 2 * ca K φ g a ^ 2) * ww ((K : ℝ)⁻¹ • x) := by
        refine lintegral_mono fun x ↦ ?_
        have b1 := hC1 K hK φ G h f hf hcf a x
        have b2 := hC1 K hK φ G h g hg hcg a x
        have b3 := hC2 ((K : ℝ)⁻¹ • x)
        rw [add_comm a x] at b1 b2
        set w := ww ((K : ℝ)⁻¹ • x)
        set p := pw ((K : ℝ)⁻¹ • x)
        have hpw : p * w = 8 := pw_mul_ww _
        rw [eNorm_mul]
        calc _ ≤ ((C1 * p * ca K φ f a) * (C1 * p * ca K φ g a)) ^ 2 * (C2 * w ^ 5) := by gcongr
          _ = C1 ^ 4 * C2 * (p * w) ^ 4 * (ca K φ f a ^ 2 * ca K φ g a ^ 2) * w := by ring
          _ = _ := by
              rw [hpw]
              norm_num
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_ww hK',
          ENNReal.ofReal_mul Real.pi_pos.le]
        push_cast
        change _ = C1 ^ 4 * C2 * 4096 * ENNReal.ofReal Real.pi ^ 3 * _ * _
        ring

/-- The narrow bilinear estimate in `L²`, on a ball of radius `K`. -/
private theorem narrow_sq : ∃ C : ℝ≥0, ∀ (K : ℕ) (_ : 0 < K) (φ : P → ℝ) (G : P → P) (_ : Phase φ G)
    (f : P → ℂ) (_ : Adm f) (D : ℕ) (S1 S2 : Finset (Fin 2 → ℤ))
    (_ : ∀ ξ₁ ξ₂ ξ₃ ξ₄, ξ₁ ∈ Q0 → ξ₂ ∈ Q0 → ξ₃ ∈ Q0 → ξ₄ ∈ Q0 → cell K ξ₁ ∈ S1 → cell K ξ₂ ∈ S2 →
      cell K ξ₃ ∈ S1 → cell K ξ₄ ∈ S2 →
      (∀ k, |Su φ ξ₁ k + Su φ ξ₂ k - (Su φ ξ₃ k + Su φ ξ₄ k)| < (K : ℝ)⁻¹) →
      nearc D (cell K ξ₁) (cell K ξ₃) ∧ nearc D (cell K ξ₂) (cell K ξ₄)) (a : V),
    ∫⁻ v in Metric.closedBall 0 (K : ℝ), (‖∑ m ∈ S1, Ext volume (Su φ) (pc K m f) (a + v)‖ₑ *
        ‖∑ m ∈ S2, Ext volume (Su φ) (pc K m f) (a + v)‖ₑ) ^ 2 ≤
      C * ((2 * D + 1) ^ 4 : ℕ) * ENNReal.ofReal (K : ℝ) ^ 3 *
        ((∑ m ∈ S1, ca K φ (pc K m f) a ^ 2) * ∑ m ∈ S2, ca K φ (pc K m f) a ^ 2) := by
  obtain ⟨C, hC⟩ := quad_piece
  refine ⟨C, fun K hK φ G h f hf D S1 S2 hbi a ↦ ?_⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hSu := measurable_Su h.meas
  set E : (Fin 2 → ℤ) → V → ℂ := fun m ↦ Ext volume (Su φ) (pc K m f) with hE
  have mE : ∀ m, Measurable (E m) := fun m ↦ measurable_Ext_adm h.meas (hf.pc K m)
  let near : ((Fin 2 → ℤ) × (Fin 2 → ℤ)) → ((Fin 2 → ℤ) × (Fin 2 → ℤ)) → Prop :=
    fun p q ↦ nearc D p.1 q.1 ∧ nearc D p.2 q.2
  let _ : DecidableRel near := fun p q ↦ instDecidableAnd
  have hcard : ∀ p ∈ S1 ×ˢ S2, ((S1 ×ˢ S2).filter (near p)).card ≤ (2 * D + 1) ^ 4 := by
    intro p _
    have hsub : (S1 ×ˢ S2).filter (near p) ⊆
        (S1.filter (nearc D p.1)) ×ˢ (S2.filter (nearc D p.2)) := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨hq.1.1, hq.2.1⟩, hq.1.2, hq.2.2⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product]
    calc _ ≤ (2 * D + 1) ^ 2 * (2 * D + 1) ^ 2 :=
          Nat.mul_le_mul (card_nearc D S1 p.1) (card_nearc D S2 p.2)
      _ = _ := by ring
  have horth := orth_sum_Hw_at (X := P × P) (S1 ×ˢ S2) near ((2 * D + 1) ^ 4)
    (fun i j hij ↦ ⟨nearc_symm _ _ hij.1, nearc_symm _ _ hij.2⟩) hcard
    (μ := (volume : Measure P).prod volume) (Φ := fun p : P × P ↦ Su φ p.1 + Su φ p.2)
    ((hSu.comp measurable_fst).add (hSu.comp measurable_snd))
    (f := fun q p ↦ pc K q.1 f p.1 * pc K q.2 f p.2)
    (fun q ↦ (hf.pc K q.1).integrable.mul_prod (hf.pc K q.2).integrable) hK' (by
      intro i hi j hj hij ξ η h1 h2
      rw [Finset.mem_product] at hi hj
      have x1 := pc_ne_zero (left_ne_zero_of_mul h1)
      have x2 := pc_ne_zero (right_ne_zero_of_mul h1)
      have x3 := pc_ne_zero (left_ne_zero_of_mul h2)
      have x4 := pc_ne_zero (right_ne_zero_of_mul h2)
      by_contra hcon
      push Not at hcon
      have := hbi ξ.1 ξ.2 η.1 η.2 (hf.mem x1.2) (hf.mem x2.2) (hf.mem x3.2) (hf.mem x4.2)
        (x1.1 ▸ hi.1) (x2.1 ▸ hi.2) (x3.1 ▸ hj.1) (x4.1 ▸ hj.2)
        (fun k ↦ by simpa only [Pi.add_apply] using hcon k)
      rw [x1.1, x2.1, x3.1, x4.1] at this
      exact hij this) a
  simp only [Ext_prod] at horth
  have hsum : ∀ x, ∑ i ∈ S1 ×ˢ S2, Ext volume (Su φ) (pc K i.1 f) x *
      Ext volume (Su φ) (pc K i.2 f) x = (∑ m ∈ S1, E m x) * ∑ m ∈ S2, E m x := by
    intro x
    rw [Finset.sum_mul_sum, Finset.sum_product]
  simp only [hsum] at horth
  have hball : ∫⁻ v in Metric.closedBall 0 (K : ℝ), (‖∑ m ∈ S1, E m (a + v)‖ₑ *
      ‖∑ m ∈ S2, E m (a + v)‖ₑ) ^ 2 ≤ ∫⁻ x, ‖(∑ m ∈ S1, E m x) * ∑ m ∈ S2, E m x‖ₑ ^ 2 *
        ENNReal.ofReal (Hw ((K : ℝ)⁻¹ • (x - a))) := by
    rw [lintegral_shift _ a, ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    refine lintegral_mono fun v ↦ ?_
    by_cases hv : v ∈ Metric.closedBall (0 : V) K
    · rw [indicator_of_mem hv, add_sub_cancel_right, eNorm_mul, add_comm v a]
      refine le_mul_of_one_le_right' ?_
      rw [ENNReal.one_le_ofReal]
      refine one_le_Hw fun i ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hK'), inv_mul_le_one₀ hK']
      exact (norm_le_pi_norm v i).trans (by simpa using hv)
    · rw [indicator_of_notMem hv]
      exact zero_le
  refine hball.trans (horth.trans ?_)
  have hpc : ∀ m ξ η, pc K m f ξ ≠ 0 → pc K m f η ≠ 0 → cell K ξ = cell K η :=
    fun m ξ η h1 h2 ↦ (pc_ne_zero h1).1.trans (pc_ne_zero h2).1.symm
  calc _ ≤ (((2 * D + 1) ^ 4 : ℕ) : ℝ≥0∞) * ∑ i ∈ S1 ×ˢ S2, C * ENNReal.ofReal (K : ℝ) ^ 3 *
        (ca K φ (pc K i.1 f) a ^ 2 * ca K φ (pc K i.2 f) a ^ 2) := by
        refine mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ ?_) _
        exact hC K hK φ G h _ _ (hf.pc K i.1) (hf.pc K i.2) (hpc i.1) (hpc i.2) a
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_product, Finset.sum_mul_sum]
        ring

/-! ### The local broad-narrow inequality -/

/-- For positive `K`, three cells whose corner gradients span a triangle of area at least
`10 / K`. -/
private def trans (G : P → P) (K : ℕ) (t : Fin 3 → Fin 2 → ℤ) : Prop :=
  20 * (K : ℝ)⁻¹ ≤ |wd (G (pt K (t 1)) - G (pt K (t 0))) (G (pt K (t 2)) - G (pt K (t 0)))|

open scoped Classical in
/-- The transverse triples of cells. -/
private def TT (G : P → P) (K : ℕ) : Finset (Fin 3 → Fin 2 → ℤ) :=
  (Fintype.piFinset fun _ ↦ grid K).filter (trans G K)

private theorem sigma_split {K1 K' : ℕ} (hK1 : 0 < K1) (hK' : 0 < K') {φ : P → ℝ}
    (hφ : Measurable φ)
    {f : P → ℂ} (hf : Adm f) (s : Fin 2 → ℤ) (x : V) :
    Ext volume (Su φ) (pc K1 s f) x =
      ∑ m ∈ (grid (K1 * K')).filter (fun m ↦ par K' m = s),
        Ext volume (Su φ) (pc (K1 * K') m f) x := by
  rw [← Ext_sum _ _ (measurable_Su hφ) fun m _ ↦ (hf.pc _ m).integrable]
  congr 1
  ext ξ
  rw [← sum_pc (Nat.mul_pos hK1 hK') (hf.pc K1 s).supp ξ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pc_pc K1 K' hK']
  split_ifs <;> rfl

/-- Sums of pieces are controlled by the local averages. -/
private theorem sum_piece_le : ∃ C : ℝ≥0, ∀ (K : ℕ) (_ : 0 < K) (φ : P → ℝ) (G : P → P)
    (_ : Phase φ G)
    (f : P → ℂ) (_ : Adm f) (S : Finset (Fin 2 → ℤ)) (a v : V) (_ : ‖v‖ ≤ K),
    ‖∑ m ∈ S, Ext volume (Su φ) (pc K m f) (a + v)‖ₑ ≤ C * ∑ m ∈ S, ca K φ (pc K m f) a := by
  obtain ⟨C, hC⟩ := loc_const
  refine ⟨C * 64, fun K hK φ G h f hf S a v hv ↦ ?_⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hp : pw ((K : ℝ)⁻¹ • v) ≤ 64 := by
    have : pw ((K : ℝ)⁻¹ • v) ≤ ENNReal.ofReal (2 * (1 + 1 ^ 2)) ^ 3 := by
      refine pw_le fun i ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hK'), inv_mul_le_one₀ hK']
      exact (norm_le_pi_norm v i).trans hv
    norm_num at this
    exact this
  refine (eNorm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  refine (hC K hK φ G h _ (hf.pc K m) (fun ξ η h1 h2 ↦
    (pc_ne_zero h1).1.trans (pc_ne_zero h2).1.symm) a v).trans ?_
  push_cast
  gcongr

private theorem card_grid (K : ℕ) : (grid K).card = K ^ 2 := by
  rw [grid, Fintype.card_piFinset]
  simp

private theorem wd_sub_right (u a b : P) : wd u (a - b) = wd u a - wd u b := by
  simp only [wd, Pi.sub_apply]
  ring

/-- The two separated families of significant cells are biorthogonal when no triple is
transverse. -/
private theorem narrow_near {K1 K' : ℕ} (hK1 : 0 < K1) (hK' : 0 < K')
    (hbig : 50000 * K1 ^ 2 ≤ K1 * K') {φ : P → ℝ} {G : P → P} (h : Phase φ G)
    {S : Finset (Fin 2 → ℤ)} (hS : S ⊆ grid (K1 * K')) {s1 s2 : Fin 2 → ℤ}
    (hfar : ¬ nearc 1 s1 s2) (hnar : ∀ t : Fin 3 → Fin 2 → ℤ, (∀ j, t j ∈ S) →
      ¬ trans G (K1 * K') t) {m1 m2 : Fin 2 → ℤ} (hm1 : m1 ∈ S) (hm2 : m2 ∈ S)
    (hp1 : par K' m1 = s1) (hp2 : par K' m2 = s2) :
    S.card ≤ (90 * K1) * (K1 * K') ∧
    ∀ ξ₁ ξ₂ ξ₃ ξ₄, ξ₁ ∈ Q0 → ξ₂ ∈ Q0 → ξ₃ ∈ Q0 → ξ₄ ∈ Q0 →
      cell (K1 * K') ξ₁ ∈ S.filter (fun m ↦ par K' m = s1) →
      cell (K1 * K') ξ₂ ∈ S.filter (fun m ↦ par K' m = s2) →
      cell (K1 * K') ξ₃ ∈ S.filter (fun m ↦ par K' m = s1) →
      cell (K1 * K') ξ₄ ∈ S.filter (fun m ↦ par K' m = s2) →
      (∀ k, |Su φ ξ₁ k + Su φ ξ₂ k - (Su φ ξ₃ k + Su φ ξ₄ k)| < ((K1 * K' : ℕ) : ℝ)⁻¹) →
      nearc (130 * K1 + 2) (cell (K1 * K') ξ₁) (cell (K1 * K') ξ₃) ∧
        nearc (130 * K1 + 2) (cell (K1 * K') ξ₂) (cell (K1 * K') ξ₄) := by
  set K := K1 * K' with hKdef
  have hK : 0 < K := Nat.mul_pos hK1 hK'
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1r : (0 : ℝ) < K1 := by exact_mod_cast hK1
  set q : ℝ := (K : ℝ)⁻¹ with hq
  have hq0 : 0 < q := inv_pos.2 hKr
  have hqK : 50000 * q * (K1 : ℝ) ^ 2 ≤ 1 := by
    have : (50000 : ℝ) * (K1 : ℝ) ^ 2 ≤ K := by exact_mod_cast hbig
    calc 50000 * q * (K1 : ℝ) ^ 2 = q * (50000 * (K1 : ℝ) ^ 2) := by ring
      _ ≤ q * K := by gcongr
      _ = 1 := inv_mul_cancel₀ hKr.ne'
  have hcellK1 : ∀ ξ, cell K1 ξ = par K' (cell K ξ) := by
    intro ξ
    ext i
    exact cell_refine K1 K' hK' ξ i
  set p1 := pt K m1 with hp1d
  set p2 := pt K m2 with hp2d
  have hp1Q : p1 ∈ Q0 := pt_mem hK (hS hm1)
  have hp2Q : p2 ∈ Q0 := pt_mem hK (hS hm2)
  have hsep : (K1 : ℝ)⁻¹ ≤ ‖p2 - p1‖ := by
    refine far_of_not_near hK1 fun hn ↦ hfar ?_
    rw [hcellK1, hcellK1, cell_pt hK, cell_pt hK, hp1, hp2] at hn
    exact nearc_symm _ _ hn
  set u := G p2 - G p1 with hu
  have hw : ∀ m ∈ S, |wd u (G (pt K m) - G p1)| ≤ 20 * q := by
    intro m hm
    have := hnar ![m1, m2, m] (fun j ↦ by fin_cases j <;> assumption)
    rw [trans, not_le] at this
    exact this.le
  have hu1 : ‖u‖ ≤ 1001 / 1000 := (h.grad_upper hp2Q hp1Q).trans (by
    linarith [norm_sub_le_one hp2Q hp1Q])
  have hu2 : 999 / 1000 * (K1 : ℝ)⁻¹ ≤ ‖u‖ :=
    (mul_le_mul_of_nonneg_left hsep (by norm_num)).trans (h.grad_lower hp2Q hp1Q)
  refine ⟨strip_card h hK1 hK hS hp1Q hp2Q hsep hw, ?_⟩
  intro ξ₁ ξ₂ ξ₃ ξ₄ q1 q2 q3 q4 c1 c2 c3 c4 hd
  have hpt : ∀ ξ ∈ Q0, cell K ξ ∈ S → |wd u (G ξ - G p1)| ≤ 23 * q := by
    intro ξ hξ hc
    have a1 := hw _ hc
    have a2 : ‖ξ - pt K (cell K ξ)‖ ≤ q := cell_close_norm hK (cell_pt hK _).symm
    have a3 := (h.grad_upper hξ (pt_mem hK (hS hc))).trans
      (mul_le_mul_of_nonneg_left a2 (by norm_num))
    have a4 : |wd u (G ξ - G (pt K (cell K ξ)))| ≤ 2 * (1001 / 1000) * (1001 / 1000 * q) :=
      abs_wd_le (fun i ↦ (abs_coord_le u i).trans hu1) (fun i ↦ (abs_coord_le _ i).trans a3)
    have e : wd u (G ξ - G p1) =
        wd u (G ξ - G (pt K (cell K ξ))) + wd u (G (pt K (cell K ξ)) - G p1) := by
      simp only [wd_sub_right]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  have hdiff : ∀ ξ ∈ Q0, ∀ η ∈ Q0, cell K ξ ∈ S → cell K η ∈ S →
      |wd u (G ξ - G η)| ≤ 46 * q := by
    intro ξ hξ η hη c c'
    have e : wd u (G ξ - G η) = wd u (G ξ - G p1) - wd u (G η - G p1) := by
      simp only [wd_sub_right]
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith [hpt ξ hξ c, hpt η hη c']
  rw [Finset.mem_filter] at c1 c2 c3 c4
  have hsep32 : (K1 : ℝ)⁻¹ ≤ ‖ξ₃ - ξ₂‖ := by
    refine far_of_not_near hK1 fun hn ↦ hfar ?_
    rwa [hcellK1, hcellK1, c3.2, c2.2] at hn
  have fin := biorth h hK1 hq0 hqK q1 q2 q3 q4 hu2 hsep32 (hdiff _ q1 _ q3 c1.1 c3.1)
    (hdiff _ q3 _ q2 c3.1 c2.1) hd
  exact ⟨near_of_close hK (by push_cast; linarith) fin.1,
    near_of_close hK (by push_cast; linarith) fin.2⟩

/-- The narrow contribution in `L^{7/4}`. -/
private theorem narrow_int : ∃ C : ℝ≥0, ∀ (K1 K' : ℕ) (_ : 0 < K1) (_ : 0 < K')
    (_ : 50000 * K1 ^ 2 ≤ K1 * K') (φ : P → ℝ) (G : P → P) (_ : Phase φ G) (f : P → ℂ) (_ : Adm f)
    (S : Finset (Fin 2 → ℤ)) (_ : S ⊆ grid (K1 * K')) (s1 s2 : Fin 2 → ℤ) (_ : ¬ nearc 1 s1 s2)
    (_ : ∀ t : Fin 3 → Fin 2 → ℤ, (∀ j, t j ∈ S) → ¬ trans G (K1 * K') t) (a : V),
    ∫⁻ v in Metric.closedBall 0 (((K1 * K' : ℕ) : ℝ) / 2),
      (‖∑ m ∈ S.filter (fun m ↦ par K' m = s1), Ext volume (Su φ) (pc (K1 * K') m f) (a + v)‖ₑ *
        ‖∑ m ∈ S.filter (fun m ↦ par K' m = s2),
          Ext volume (Su φ) (pc (K1 * K') m f) (a + v)‖ₑ) ^ (7 / 4 : ℝ) ≤
      (C * ((2 * (130 * K1 + 2) + 1) ^ 4 : ℕ)) ^ (7 / 8 : ℝ) *
        ((90 * K1 : ℕ) : ℝ≥0∞) ^ (3 / 4 : ℝ) * (ENNReal.ofReal ((K1 * K' : ℕ) : ℝ) ^ 3 *
          ((K1 * K' : ℕ) : ℝ≥0∞) ^ (3 / 4 : ℝ) *
            ∑ m ∈ S, ca (K1 * K') φ (pc (K1 * K') m f) a ^ (7 / 2 : ℝ)) := by
  obtain ⟨C, hC⟩ := narrow_sq
  refine ⟨C, fun K1 K' hK1 hK' hbig φ G h f hf S hS s1 s2 hfar hnar a ↦ ?_⟩
  set K := K1 * K' with hKdef
  have hK : 0 < K := Nat.mul_pos hK1 hK'
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set S1 := S.filter fun m ↦ par K' m = s1 with hS1
  set S2 := S.filter fun m ↦ par K' m = s2 with hS2
  set E : (Fin 2 → ℤ) → V → ℂ := fun m ↦ Ext volume (Su φ) (pc K m f) with hE
  have mE : ∀ m, Measurable (E m) := fun m ↦ measurable_Ext_adm h.meas (hf.pc K m)
  set c : (Fin 2 → ℤ) → ℝ≥0∞ := fun m ↦ ca K φ (pc K m f) a with hc
  by_cases he1 : S1 = ∅
  · simp [he1]
  by_cases he2 : S2 = ∅
  · simp [he2]
  obtain ⟨m1, hm1⟩ := Finset.nonempty_iff_ne_empty.2 he1
  obtain ⟨m2, hm2⟩ := Finset.nonempty_iff_ne_empty.2 he2
  have hm1' := Finset.mem_filter.1 hm1
  have hm2' := Finset.mem_filter.1 hm2
  obtain ⟨hcard, hbi⟩ := narrow_near hK1 hK' hbig h hS hfar hnar hm1'.1 hm2'.1 hm1'.2 hm2'.2
  have hsq := hC K hK φ G h f hf (130 * K1 + 2) S1 S2 hbi a
  set M : ℝ≥0∞ := C * ((2 * (130 * K1 + 2) + 1) ^ 4 : ℕ) with hM
  set y := ENNReal.ofReal (K : ℝ) with hy
  set g : V → ℝ≥0∞ := fun v ↦ ‖∑ m ∈ S1, E m (a + v)‖ₑ * ‖∑ m ∈ S2, E m (a + v)‖ₑ with hg
  have mg : Measurable g := by fun_prop
  set Z := ∑ m ∈ S, c m ^ 2 with hZ
  have hX : ∑ m ∈ S1, c m ^ 2 ≤ Z := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hY : ∑ m ∈ S2, c m ^ 2 ≤ Z := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hball2 : ∫⁻ v in Metric.closedBall 0 ((K : ℝ) / 2), g v ^ 2 ≤ M * y ^ 3 * (Z * Z) := by
    refine (lintegral_mono_set (Metric.closedBall_subset_closedBall (by linarith))).trans
      (hsq.trans ?_)
    gcongr
  have hvol : volume (Metric.closedBall (0 : V) ((K : ℝ) / 2)) = y ^ 3 := by
    rw [volume_ball _ (by positivity), hy]
    congr 2
    ring
  set J := ∫⁻ v in Metric.closedBall 0 ((K : ℝ) / 2), g v ^ (7 / 4 : ℝ) with hJ
  have hjen : J ^ (8 / 7 : ℝ) ≤ (y ^ 3) ^ (1 / 7 : ℝ) * (M * y ^ 3 * (Z * Z)) := by
    have hj := jensen_weight (μ := volume.restrict (Metric.closedBall (0 : V) ((K : ℝ) / 2)))
      (q := 8 / 7) (by norm_num) (a := fun _ ↦ 1) (b := fun v ↦ g v ^ (7 / 4 : ℝ))
      measurable_const (by fun_prop)
    simp only [one_mul, lintegral_const, Measure.restrict_apply_univ, hvol, ← ENNReal.rpow_mul]
      at hj
    norm_num at hj
    norm_num
    exact hj.trans (mul_le_mul_right hball2 _)
  have hyt : y ≠ ⊤ := ENNReal.ofReal_ne_top
  have hJ2 : J ≤ M ^ (7 / 8 : ℝ) * (y ^ 3 * Z ^ (7 / 4 : ℝ)) := by
    have h1 := ENNReal.rpow_le_rpow hjen (by norm_num : (0 : ℝ) ≤ 7 / 8)
    rw [← ENNReal.rpow_mul] at h1
    norm_num at h1
    refine h1.trans (le_of_eq ?_)
    have e1 : (y ^ 3) ^ (1 / 7 : ℝ) * (M * y ^ 3 * (Z * Z)) =
        M * ((y ^ 3) ^ (8 / 7 : ℝ) * Z ^ 2) := by
      have : (y ^ 3) ^ (8 / 7 : ℝ) = (y ^ 3) ^ (1 / 7 : ℝ) * y ^ 3 := by
        conv_rhs => rw [← ENNReal.rpow_one (y ^ 3), ← ENNReal.rpow_mul]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
      rw [this]
      ring
    have e2 : ((y ^ 3) ^ (8 / 7 : ℝ)) ^ (7 / 8 : ℝ) = y ^ 3 := by
      rw [← ENNReal.rpow_mul]
      norm_num
    have e3 : (Z ^ 2) ^ (7 / 8 : ℝ) = Z ^ (7 / 4 : ℝ) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    norm_num at e1
    rw [e1, ENNReal.mul_rpow_of_nonneg M _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg ((y ^ 3) ^ (8 / 7 : ℝ)) _ (by norm_num), e2, e3]
  have hZ2 : Z ^ (7 / 4 : ℝ) ≤ ((90 * K1 : ℕ) : ℝ≥0∞) ^ (3 / 4 : ℝ) *
      ((K : ℝ≥0∞) ^ (3 / 4 : ℝ) * ∑ m ∈ S, c m ^ (7 / 2 : ℝ)) := by
    have h1 := ENNReal.rpow_sum_le_const_mul_sum_rpow S (fun m ↦ c m ^ 2)
      (p := 7 / 4) (by norm_num)
    refine h1.trans ?_
    rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    refine mul_le_mul' ?_ (le_of_eq (Finset.sum_congr rfl fun m _ ↦ ?_))
    · norm_num
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      exact_mod_cast hcard
    · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
  refine hJ2.trans ((mul_le_mul_right (mul_le_mul_right hZ2 _) _).trans (le_of_eq ?_))
  ring

/-- The bilinear local inequality on a cube of side `K`. -/
private theorem local_ineq : ∃ B1 : ℕ → ℝ≥0, ∀ (K1 K' : ℕ) (_ : 0 < K1) (_ : 0 < K')
    (_ : 50000 * K1 ^ 2 ≤ K1 * K'), ∃ B2 : ℝ≥0, ∀ (φ : P → ℝ) (G : P → P) (_ : Phase φ G)
    (f : P → ℂ) (_ : Adm f) (s1 s2 : Fin 2 → ℤ) (_ : ¬ nearc 1 s1 s2) (a : V),
    ∫⁻ v in Metric.closedBall 0 (((K1 * K' : ℕ) : ℝ) / 2),
      (‖Ext volume (Su φ) (pc K1 s1 f) (a + v)‖ₑ *
        ‖Ext volume (Su φ) (pc K1 s2 f) (a + v)‖ₑ) ^ (7 / 4 : ℝ) ≤
      ENNReal.ofReal ((K1 * K' : ℕ) : ℝ) ^ 3 *
        (B1 K1 * ((K1 * K' : ℕ) : ℝ≥0∞) ^ (3 / 4 : ℝ) *
          ∑ m ∈ grid (K1 * K'), ca (K1 * K') φ (pc (K1 * K') m f) a ^ (7 / 2 : ℝ) +
        B2 * ∑ t ∈ TT G (K1 * K'),
          (∏ j, ca (K1 * K') φ (pc (K1 * K') (t j) f) a) ^ (7 / 6 : ℝ)) := by
  obtain ⟨C, hC⟩ := sum_piece_le
  obtain ⟨C2, hC2⟩ := narrow_int
  refine ⟨fun K1 ↦ 2 * ((C2 * ((2 * (130 * K1 + 2) + 1) ^ 4 : ℕ)) ^ (7 / 8 : ℝ) *
    ((90 * K1 : ℕ) : ℝ≥0) ^ (3 / 4 : ℝ) + (2 * C ^ 2) ^ (7 / 4 : ℝ)), fun K1 K' hK1 hK' hbig ↦ ?_⟩
  set K := K1 * K' with hKdef
  have hK : 0 < K := Nat.mul_pos hK1 hK'
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hKe0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK.ne'
  have hKet : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  refine ⟨((C * K ^ 2) ^ 2) ^ (7 / 4 : ℝ) * ((K : ℝ≥0) ^ 12) ^ (7 / 6 : ℝ),
    fun φ G h f hf s1 s2 hfar a ↦ ?_⟩
  set E : (Fin 2 → ℤ) → V → ℂ := fun m ↦ Ext volume (Su φ) (pc K m f) with hE
  have mE : ∀ m, Measurable (E m) := fun m ↦ measurable_Ext_adm h.meas (hf.pc K m)
  set c : (Fin 2 → ℤ) → ℝ≥0∞ := fun m ↦ ca K φ (pc K m f) a with hc
  set S := grid K with hS
  have hSne : S.Nonempty := ⟨_, cell_mem_grid hK zero_mem_Q0⟩
  obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image S c hSne
  set y := ENNReal.ofReal (K : ℝ) with hy
  have hvol : volume (Metric.closedBall (0 : V) ((K : ℝ) / 2)) = y ^ 3 := by
    rw [volume_ball _ (by positivity), hy]
    congr 2
    ring
  have hballm : MeasurableSet (Metric.closedBall (0 : V) ((K : ℝ) / 2)) :=
    Metric.isClosed_closedBall.measurableSet
  have hvK : ∀ v ∈ Metric.closedBall (0 : V) ((K : ℝ) / 2), ‖v‖ ≤ K := fun v hv ↦ by
    rw [mem_closedBall_zero_iff] at hv
    linarith
  have hF : ∀ s x, Ext volume (Su φ) (pc K1 s f) x =
      ∑ m ∈ S.filter (fun m ↦ par K' m = s), E m x :=
    fun s x ↦ sigma_split hK1 hK' h.meas hf s x
  simp only [hF]
  -- crude bounds for sums of pieces
  have hcrude : ∀ S' ⊆ S, ∀ (B : ℝ≥0∞), (∀ m ∈ S', c m ≤ B) →
      ∀ v ∈ Metric.closedBall (0 : V) ((K : ℝ) / 2),
        ‖∑ m ∈ S', E m (a + v)‖ₑ ≤ C * (K ^ 2 * B) := by
    intro S' hS' B hB v hv
    refine (hC K hK φ G h f hf S' a v (hvK v hv)).trans ?_
    refine mul_le_mul_right ((Finset.sum_le_card_nsmul _ _ _ hB).trans ?_) _
    rw [nsmul_eq_mul]
    refine mul_le_mul_left ?_ _
    have := (Finset.card_le_card hS').trans (card_grid K).le
    exact_mod_cast this
  by_cases hb : ∃ t : Fin 3 → Fin 2 → ℤ, (∀ j, t j ∈ S ∧ c m0 ≤ K ^ 4 * c (t j)) ∧ trans G K t
  · -- a transverse triple of significant cells
    obtain ⟨t, ht, htr⟩ := hb
    have htT : t ∈ TT G K := by
      classical
      rw [TT, Finset.mem_filter]
      exact ⟨Fintype.mem_piFinset.2 fun j ↦ (ht j).1, htr⟩
    have h3 : c m0 ^ 3 ≤ (K : ℝ≥0∞) ^ 12 * ∏ j, c (t j) := by
      calc c m0 ^ 3 = ∏ _j : Fin 3, c m0 := by simp
        _ ≤ ∏ j, (K : ℝ≥0∞) ^ 4 * c (t j) := Finset.prod_le_prod fun j _ ↦ (ht j).2
        _ = _ := by
            rw [Finset.prod_mul_distrib]
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring
    have hpt : ∀ v ∈ Metric.closedBall (0 : V) ((K : ℝ) / 2),
        (‖∑ m ∈ S.filter (fun m ↦ par K' m = s1), E m (a + v)‖ₑ *
          ‖∑ m ∈ S.filter (fun m ↦ par K' m = s2), E m (a + v)‖ₑ) ^ (7 / 4 : ℝ) ≤
        ((C * (K : ℝ≥0∞) ^ 2) ^ 2) ^ (7 / 4 : ℝ) * (((K : ℝ≥0∞) ^ 12) ^ (7 / 6 : ℝ) *
          (∏ j, c (t j)) ^ (7 / 6 : ℝ)) := by
      intro v hv
      have b1 := hcrude _ (Finset.filter_subset (fun m ↦ par K' m = s1) S) (c m0)
        (fun m hm ↦ hmax m (Finset.mem_filter.1 hm).1) v hv
      have b2 := hcrude _ (Finset.filter_subset (fun m ↦ par K' m = s2) S) (c m0)
        (fun m hm ↦ hmax m (Finset.mem_filter.1 hm).1) v hv
      calc _ ≤ ((C * (K ^ 2 * c m0)) * (C * (K ^ 2 * c m0))) ^ (7 / 4 : ℝ) :=
            ENNReal.rpow_le_rpow (mul_le_mul' b1 b2) (by norm_num)
        _ = ((C * (K : ℝ≥0∞) ^ 2) ^ 2) ^ (7 / 4 : ℝ) * (c m0 ^ 2) ^ (7 / 4 : ℝ) := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
            congr 1
            ring
        _ = ((C * (K : ℝ≥0∞) ^ 2) ^ 2) ^ (7 / 4 : ℝ) * (c m0 ^ 3) ^ (7 / 6 : ℝ) := by
            congr 1
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast,
              ← ENNReal.rpow_mul]
            norm_num
        _ ≤ _ := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
            exact mul_le_mul_right (ENNReal.rpow_le_rpow h3 (by norm_num)) _
    refine (setLIntegral_mono' hballm hpt).trans ?_
    rw [setLIntegral_const, hvol, mul_comm _ (y ^ 3)]
    refine mul_le_mul_right (le_trans ?_ le_add_self) _
    have hsingle : (∏ j, c (t j)) ^ (7 / 6 : ℝ) ≤
        ∑ t ∈ TT G K, (∏ j, c (t j)) ^ (7 / 6 : ℝ) :=
      Finset.single_le_sum (f := fun t : Fin 3 → Fin 2 → ℤ ↦ (∏ j, c (t j)) ^ (7 / 6 : ℝ))
        (fun _ _ ↦ zero_le) htT
    rw [← mul_assoc]
    refine mul_le_mul' (le_of_eq ?_) hsingle
    push_cast
    rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
    push_cast
    rfl
  · -- no transverse triple
    push Not at hb
    set Sg := S.filter fun m ↦ c m0 ≤ K ^ 4 * c m with hSg
    have hSgS : Sg ⊆ S := Finset.filter_subset _ _
    have hnar : ∀ t : Fin 3 → Fin 2 → ℤ, (∀ j, t j ∈ Sg) → ¬ trans G K t := fun t ht ↦
      hb t fun j ↦ Finset.mem_filter.1 (ht j)
    have hN := hC2 K1 K' hK1 hK' hbig φ G h f hf Sg hSgS s1 s2 hfar hnar a
    rw [← hKdef] at hN
    set g : V → ℝ≥0∞ := fun v ↦ ‖∑ m ∈ Sg.filter (fun m ↦ par K' m = s1), E m (a + v)‖ₑ *
      ‖∑ m ∈ Sg.filter (fun m ↦ par K' m = s2), E m (a + v)‖ₑ with hg
    have mg : Measurable g := by fun_prop
    -- the insignificant cells
    have hins : ∀ s, ∀ v ∈ Metric.closedBall (0 : V) ((K : ℝ) / 2),
        ‖∑ m ∈ (S.filter fun m ↦ ¬ c m0 ≤ K ^ 4 * c m).filter (fun m ↦ par K' m = s),
          E m (a + v)‖ₑ ≤ C * ((K : ℝ≥0∞) ^ 2)⁻¹ * c m0 := by
      intro s v hv
      refine (hcrude _ ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        (((K : ℝ≥0∞) ^ 4)⁻¹ * c m0) (fun m hm ↦ ?_) v hv).trans (le_of_eq ?_)
      · have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hm).1).2
        rw [not_le] at h1
        rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
          (Or.inl (by finiteness)), mul_comm]
        exact h1.le
      · have : (K : ℝ≥0∞) ^ 2 * ((K : ℝ≥0∞) ^ 4)⁻¹ = ((K : ℝ≥0∞) ^ 2)⁻¹ := by
          rw [show (K : ℝ≥0∞) ^ 4 = K ^ 2 * K ^ 2 by ring, ENNReal.mul_inv (Or.inl (by positivity))
            (Or.inl (by finiteness)), ← mul_assoc, ENNReal.mul_inv_cancel (by positivity)
            (by finiteness), one_mul]
        rw [← mul_assoc (_ ^ 2), this]
        ring
    have hsp : ∀ s x, ∑ m ∈ S.filter (fun m ↦ par K' m = s), E m x =
        ∑ m ∈ Sg.filter (fun m ↦ par K' m = s), E m x +
        ∑ m ∈ (S.filter fun m ↦ ¬ c m0 ≤ K ^ 4 * c m).filter (fun m ↦ par K' m = s), E m x := by
      intro s x
      rw [hSg, Finset.filter_filter, Finset.filter_filter,
        ← Finset.sum_filter_add_sum_filter_not (S.filter fun m ↦ par K' m = s)
          (fun m ↦ c m0 ≤ K ^ 4 * c m), Finset.filter_filter, Finset.filter_filter]
      simp only [and_comm]
    have hK2 : (K : ℝ≥0∞) ^ 2 * ((K : ℝ≥0∞) ^ 2)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by positivity) (by finiteness)
    have hK2' : ((K : ℝ≥0∞) ^ 2)⁻¹ ≤ K ^ 2 := by
      have h1 : (1 : ℝ≥0∞) ≤ (K : ℝ≥0∞) ^ 2 := one_le_pow₀ (by exact_mod_cast hK)
      exact (ENNReal.inv_le_one.2 h1).trans h1
    have hpt : ∀ v ∈ Metric.closedBall (0 : V) ((K : ℝ) / 2),
        (‖∑ m ∈ S.filter (fun m ↦ par K' m = s1), E m (a + v)‖ₑ *
          ‖∑ m ∈ S.filter (fun m ↦ par K' m = s2), E m (a + v)‖ₑ) ^ (7 / 4 : ℝ) ≤
        2 * (g v ^ (7 / 4 : ℝ) + (2 * C ^ 2) ^ (7 / 4 : ℝ) * c m0 ^ (7 / 2 : ℝ)) := by
      intro v hv
      have b1 := hcrude (Sg.filter fun m ↦ par K' m = s1)
        ((Finset.filter_subset _ _).trans hSgS) (c m0)
        (fun m hm ↦ hmax m (hSgS (Finset.mem_filter.1 hm).1)) v hv
      have b2 := hcrude _ (Finset.filter_subset (fun m ↦ par K' m = s2) S) (c m0)
        (fun m hm ↦ hmax m (Finset.mem_filter.1 hm).1) v hv
      have b3 := hins s1 v hv
      have b4 := hins s2 v hv
      have hprod : ‖∑ m ∈ S.filter (fun m ↦ par K' m = s1), E m (a + v)‖ₑ *
          ‖∑ m ∈ S.filter (fun m ↦ par K' m = s2), E m (a + v)‖ₑ ≤
          g v + 2 * C ^ 2 * c m0 ^ 2 := by
        rw [hsp s1]
        set A1 := ∑ m ∈ Sg.filter (fun m ↦ par K' m = s1), E m (a + v)
        set N1 := ∑ m ∈ (S.filter fun m ↦ ¬ c m0 ≤ K ^ 4 * c m).filter (fun m ↦ par K' m = s1),
          E m (a + v)
        have hA2 : ‖∑ m ∈ S.filter (fun m ↦ par K' m = s2), E m (a + v)‖ₑ ≤
            ‖∑ m ∈ Sg.filter (fun m ↦ par K' m = s2), E m (a + v)‖ₑ +
              C * ((K : ℝ≥0∞) ^ 2)⁻¹ * c m0 := by
          rw [hsp s2]
          exact (eNorm_add_le _ _).trans (add_le_add_right b4 _)
        calc _ ≤ (‖A1‖ₑ + ‖N1‖ₑ) * ‖∑ m ∈ S.filter (fun m ↦ par K' m = s2), E m (a + v)‖ₑ :=
              mul_le_mul_left (eNorm_add_le _ _) _
          _ = ‖A1‖ₑ * ‖∑ m ∈ S.filter (fun m ↦ par K' m = s2), E m (a + v)‖ₑ +
              ‖N1‖ₑ * ‖∑ m ∈ S.filter (fun m ↦ par K' m = s2), E m (a + v)‖ₑ := add_mul _ _ _
          _ ≤ ‖A1‖ₑ * (‖∑ m ∈ Sg.filter (fun m ↦ par K' m = s2), E m (a + v)‖ₑ +
              C * ((K : ℝ≥0∞) ^ 2)⁻¹ * c m0) +
              (C * ((K : ℝ≥0∞) ^ 2)⁻¹ * c m0) * (C * (K ^ 2 * c m0)) :=
              add_le_add (mul_le_mul_right hA2 _) (mul_le_mul' b3 b2)
          _ = g v + (‖A1‖ₑ * (C * ((K : ℝ≥0∞) ^ 2)⁻¹ * c m0) +
              (C * ((K : ℝ≥0∞) ^ 2)⁻¹ * c m0) * (C * (K ^ 2 * c m0))) := by
              rw [mul_add, add_assoc]
          _ ≤ g v + ((C * (K ^ 2 * c m0)) * (C * ((K : ℝ≥0∞) ^ 2)⁻¹ * c m0) +
              (C * ((K : ℝ≥0∞) ^ 2)⁻¹ * c m0) * (C * (K ^ 2 * c m0))) := by gcongr
          _ = g v + 2 * C ^ 2 * c m0 ^ 2 * ((K : ℝ≥0∞) ^ 2 * ((K : ℝ≥0∞) ^ 2)⁻¹) := by ring
          _ = _ := by rw [hK2, mul_one]
      refine (ENNReal.rpow_le_rpow hprod (by norm_num)).trans ?_
      refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)).trans ?_
      refine mul_le_mul' ?_ (le_of_eq ?_)
      · calc (2 : ℝ≥0∞) ^ (7 / 4 - 1 : ℝ) ≤ 2 ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := ENNReal.rpow_one _
      · congr 1
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        congr 1
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
    refine (setLIntegral_mono' hballm hpt).trans ?_
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_right _ measurable_const,
      setLIntegral_const, hvol]
    refine le_trans ?_ (mul_le_mul_right le_self_add _)
    set W := ∑ m ∈ S, c m ^ (7 / 2 : ℝ) with hW
    have hs1 : ∑ m ∈ Sg, c m ^ (7 / 2 : ℝ) ≤ W := Finset.sum_le_sum_of_subset hSgS
    have hs2 : c m0 ^ (7 / 2 : ℝ) ≤ (K : ℝ≥0∞) ^ (3 / 4 : ℝ) * W := by
      have h1 : c m0 ^ (7 / 2 : ℝ) ≤ W :=
        Finset.single_le_sum (f := fun m ↦ c m ^ (7 / 2 : ℝ)) (fun _ _ ↦ zero_le) hm0
      refine h1.trans (le_mul_of_one_le_left' ?_)
      exact ENNReal.one_le_rpow (by exact_mod_cast hK) (by norm_num)
    have hN' := hN.trans (mul_le_mul_right (mul_le_mul_right hs1 _) _)
    refine (mul_le_mul_right (add_le_add hN' (mul_le_mul_left (mul_le_mul_right hs2 _) _)) _).trans
      (le_of_eq ?_)
    push_cast
    rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.coe_rpow_of_nonneg _ (by norm_num),
      ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
    push_cast
    ring

/-! ### Parabolic rescaling -/

/-- The local extension estimate at exponent `7 / 2` on balls of radius `R`, uniformly over the
class of phases. -/
private def Loc (R : ℝ) (M : ℝ≥0∞) : Prop :=
  ∀ (φ : P → ℝ) (G : P → P), Phase φ G → ∀ f : P → ℂ, Adm f →
    ∫⁻ x in Metric.closedBall 0 R, ‖Ext volume (Su φ) f x‖ₑ ^ (7 / 2 : ℝ) ≤
      M * ∫⁻ ξ, ‖f ξ‖ₑ ^ (7 / 2 : ℝ)

/-- The affine map onto a cell. -/
private def af (K : ℕ) (c η : P) : P := c + (K : ℝ)⁻¹ • η

/-- The rescaled phase. -/
private def rφ (φ : P → ℝ) (G : P → P) (K : ℕ) (c η : P) : ℝ :=
  (K : ℝ) ^ 2 * (φ (af K c η) - φ c - (G c 0 * η 0 + G c 1 * η 1) * (K : ℝ)⁻¹)

/-- The rescaled gradient. -/
private def rG (G : P → P) (K : ℕ) (c η : P) : P := (K : ℝ) • (G (af K c η) - G c)

private theorem af_apply (K : ℕ) (c η : P) (i : Fin 2) : af K c η i = c i + (K : ℝ)⁻¹ * η i := rfl

private theorem measurable_af (K : ℕ) (c : P) : Measurable (af K c) := by
  unfold af
  fun_prop

private theorem af_sub (K : ℕ) (c ξ η : P) (i : Fin 2) :
    af K c ξ i - af K c η i = (K : ℝ)⁻¹ * (ξ i - η i) := by
  rw [af_apply, af_apply]
  ring

private theorem norm_af_sub {K : ℕ} (c ξ η : P) : ‖af K c ξ - af K c η‖ = (K : ℝ)⁻¹ * ‖ξ - η‖ := by
  have : af K c ξ - af K c η = (K : ℝ)⁻¹ • (ξ - η) := by
    ext i
    rw [Pi.sub_apply, af_sub]
    rfl
  rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]

private theorem Phase.rescale {φ : P → ℝ} {G : P → P} (h : Phase φ G) {K : ℕ} (hK : 0 < K) {c : P}
    (hQ : ∀ η ∈ Q0, af K c η ∈ Q0) : Phase (rφ φ G K c) (rG G K c) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h0 : af K c 0 = c := by simp [af]
  refine ⟨?_, ?_, ?_, fun ξ hξ η hη i ↦ ?_, fun ξ hξ η hη ↦ ?_⟩
  · have := h.meas.comp (measurable_af K c)
    have h2 : Measurable fun η : P ↦ (G c 0 * η 0 + G c 1 * η 1) * (K : ℝ)⁻¹ := by fun_prop
    exact measurable_const.mul ((this.sub measurable_const).sub h2)
  · simp [rφ, h0]
  · simp [rG, h0]
  · have := h.lip _ (hQ ξ hξ) _ (hQ η hη) i
    rw [norm_af_sub, af_sub] at this
    have e : rG G K c ξ i - rG G K c η i - (ξ i - η i) =
        K * (G (af K c ξ) i - G (af K c η) i - (K : ℝ)⁻¹ * (ξ i - η i)) := by
      simp only [rG, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos hK']
    calc _ ≤ (K : ℝ) * (1 / 1000 * ((K : ℝ)⁻¹ * ‖ξ - η‖)) := by gcongr
      _ = _ := by field_simp
  · have := h.tay _ (hQ ξ hξ) _ (hQ η hη)
    rw [norm_af_sub, af_sub, af_sub] at this
    have e : rφ φ G K c ξ - rφ φ G K c η -
        (rG G K c η 0 * (ξ 0 - η 0) + rG G K c η 1 * (ξ 1 - η 1)) -
        ((ξ 0 - η 0) ^ 2 + (ξ 1 - η 1) ^ 2) / 2 =
        K ^ 2 * (φ (af K c ξ) - φ (af K c η) -
          (G (af K c η) 0 * ((K : ℝ)⁻¹ * (ξ 0 - η 0)) +
            G (af K c η) 1 * ((K : ℝ)⁻¹ * (ξ 1 - η 1))) -
          (((K : ℝ)⁻¹ * (ξ 0 - η 0)) ^ 2 + ((K : ℝ)⁻¹ * (ξ 1 - η 1)) ^ 2) / 2) := by
      simp only [rG, rφ, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ (K : ℝ) ^ 2 * (1 / 1000 * ((K : ℝ)⁻¹ * ‖ξ - η‖) ^ 2) := by gcongr
      _ = _ := by field_simp

/-- The linear map of space dual to the affine map onto a cell. -/
private def rM (G : P → P) (K : ℕ) (c : P) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(K : ℝ)⁻¹, 0, (K : ℝ)⁻¹ * G c 0; 0, (K : ℝ)⁻¹, (K : ℝ)⁻¹ * G c 1; 0, 0, (K : ℝ)⁻¹ ^ 2]

private theorem det_rM (G : P → P) (K : ℕ) (c : P) : (rM G K c).det = (K : ℝ)⁻¹ ^ 4 := by
  rw [rM, Matrix.det_fin_three]
  simp
  ring

private theorem dot_af (φ : P → ℝ) (G : P → P) {K : ℕ} (hK : 0 < K) (c η : P) (x : V) :
    dot x (Su φ (af K c η)) =
      dot x (Su φ c) + dot ((rM G K c).mulVec x) (Su (rφ φ G K c) η) := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  simp [dot, rM, Su, rφ, af_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  field_simp
  ring

private theorem integral_af {K : ℕ} (hK : 0 < K) (c : P) (F : P → ℂ) :
    ∫ ξ, F ξ = ((K : ℂ)⁻¹) ^ 2 * ∫ η, F (af K c η) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 := Measure.integral_comp_smul (volume : Measure P) (fun η ↦ F (c + η)) (K : ℝ)⁻¹
  rw [integral_add_left_eq_self F c] at h1
  simp only [af]
  rw [h1, Module.finrank_fin_fun, Complex.real_smul, ← mul_assoc]
  have : ((K : ℂ)⁻¹) ^ 2 * ((|((K : ℝ)⁻¹ ^ 2)⁻¹| : ℝ) : ℂ) = 1 := by
    rw [abs_of_pos (by positivity)]
    push_cast
    have : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    field_simp
  rw [this, one_mul]

private theorem lintegral_af {K : ℕ} (hK : 0 < K) (c : P) {F : P → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ η, F (af K c η) = (K : ℝ≥0∞) ^ 2 * ∫⁻ ξ, F ξ := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 := Measure.map_addHaar_smul (volume : Measure P) (inv_ne_zero hK'.ne')
  have h2 : ∫⁻ η, F (c + (K : ℝ)⁻¹ • η) = ∫⁻ y, F (c + y) ∂(Measure.map ((K : ℝ)⁻¹ • ·) volume) :=
    (lintegral_map (f := fun y ↦ F (c + y)) (by fun_prop) (by fun_prop)).symm
  simp only [af]
  rw [h2, h1, lintegral_smul_measure, lintegral_add_left_eq_self F c, smul_eq_mul,
    Module.finrank_fin_fun, abs_of_pos (by positivity)]
  congr 1
  rw [inv_pow, inv_inv, ENNReal.ofReal_pow hK'.le, ENNReal.ofReal_natCast]

/-- Parabolic rescaling of the local estimate, at an arbitrary centre. -/
private theorem rescale_loc {R : ℝ} {M : ℝ≥0∞} (hR : 0 ≤ R) (hL : Loc R M) {φ : P → ℝ}
    {G : P → P} (h : Phase φ G) {K : ℕ} (hK : 6 ≤ K) {m : Fin 2 → ℤ} {f : P → ℂ} (hf : Adm f)
    (hm : ∀ ξ, f ξ ≠ 0 → cell K ξ = m) (z : V) :
    ∫⁻ x in Metric.closedBall 0 (2 * R), ‖Ext volume (Su φ) f (x + z)‖ₑ ^ (7 / 2 : ℝ) ≤
      (K : ℝ≥0∞)⁻¹ * M * ∫⁻ ξ, ‖f ξ‖ₑ ^ (7 / 2 : ℝ) := by
  have hK0 : 0 < K := by omega
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  have hKe0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK0.ne'
  have hKet : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  by_cases h0 : ∀ ξ, f ξ = 0
  · have : ∀ x, Ext volume (Su φ) f x = 0 := fun x ↦ by simp [Ext, h0]
    simp [this]
  push Not at h0
  obtain ⟨ξ₀, hξ₀⟩ := h0
  have hmg : m ∈ grid K := by
    rw [← hm ξ₀ hξ₀]
    exact cell_mem_grid hK0 (hf.mem hξ₀)
  rw [grid, Fintype.mem_piFinset] at hmg
  have hm0 : ∀ i, (0 : ℝ) ≤ m i := fun i ↦ by exact_mod_cast (Finset.mem_Ico.1 (hmg i)).1
  have hm1 : ∀ i, (m i : ℝ) + 1 ≤ K := fun i ↦ by exact_mod_cast (Finset.mem_Ico.1 (hmg i)).2
  set c : P := fun i ↦ (m i : ℝ) * (K : ℝ)⁻¹ with hc
  have hafQ : ∀ η ∈ Q0, af K c η ∈ Q0 := by
    intro η hη i
    have e : af K c η i = (m i + η i) * (K : ℝ)⁻¹ := by
      rw [af_apply, hc]
      ring
    rw [e]
    refine ⟨mul_nonneg (add_nonneg (hm0 i) (hη i).1) (by positivity), ?_⟩
    rw [← div_eq_mul_inv, div_lt_one hK']
    linarith [(hη i).2, hm1 i]
  have hcQ : c ∈ Q0 := by
    have := hafQ 0 zero_mem_Q0
    simpa [af] using this
  have hP := h.rescale hK0 hafQ
  set f' : P → ℂ := modu (Su φ) z f with hf'
  have hSu := measurable_Su h.meas
  have hf'A : Adm f' := hf.modu hSu z
  set g : P → ℂ := fun η ↦ f' (af K c η) with hg
  have hgA : Adm g := by
    refine ⟨hf'A.meas.comp (measurable_af K c), ?_, fun η hη ↦ ?_⟩
    · obtain ⟨B, hB⟩ := hf'A.bdd
      exact ⟨B, fun η ↦ hB _⟩
    · by_contra hne
      refine hη fun i ↦ ?_
      have h1 : f (af K c η) ≠ 0 := fun h2 ↦ hne ((modu_eq_zero (Su φ) z f _).2 h2)
      have h2 := congrFun (hm _ h1) i
      have e : (K : ℝ) * af K c η i = m i + η i := by
        rw [af_apply, hc]
        field_simp
      rw [cell, e, Int.floor_eq_iff] at h2
      constructor <;> linarith [h2.1, h2.2]
  have hEg : ∀ x, ‖Ext volume (Su φ) f' x‖ₑ =
      (K : ℝ≥0∞)⁻¹ ^ 2 * ‖Ext volume (Su (rφ φ G K c)) g ((rM G K c).mulVec x)‖ₑ := by
    intro x
    have e : Ext volume (Su φ) f' x = ((K : ℂ)⁻¹) ^ 2 * (ee (dot x (Su φ c)) *
        Ext volume (Su (rφ φ G K c)) g ((rM G K c).mulVec x)) := by
      rw [Ext, integral_af hK0 c, Ext]
      congr 1
      refine Eq.trans ?_ (integral_const_mul _ _)
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      simp only [hg]
      rw [dot_af φ G hK0, ee_add]
      ring
    rw [e, eNorm_mul, eNorm_mul, enorm_ee, one_mul]
    congr 1
    rw [← ofReal_norm, norm_pow, norm_inv, Complex.norm_natCast, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos hK', ENNReal.ofReal_natCast]
  have hEm : Measurable (Ext volume (Su (rφ φ G K c)) g) :=
    (continuous_Ext (measurable_Su hP.meas) hgA.integrable).measurable
  have hB : MeasurableSet (Metric.closedBall (0 : V) R) := Metric.isClosed_closedBall.measurableSet
  have hB2 : MeasurableSet (Metric.closedBall (0 : V) (2 * R)) :=
    Metric.isClosed_closedBall.measurableSet
  have hdet : (rM G K c).det ≠ 0 := by
    rw [det_rM]
    positivity
  have hball : ∀ x ∈ Metric.closedBall (0 : V) (2 * R),
      (rM G K c).mulVec x ∈ Metric.closedBall (0 : V) R := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    have hxi : ∀ i, |x i| ≤ 2 * R := fun i ↦ (norm_le_pi_norm x i).trans hx
    have g0 := h.grad_le hcQ
    have k6 : (6 : ℝ) ≤ K := by exact_mod_cast hK
    have key : ∀ i : Fin 2, ∀ y : ℝ, |y| ≤ 2 * R →
        |(K : ℝ)⁻¹ * y + (K : ℝ)⁻¹ * G c i * x 2| ≤ R := by
      intro i y hy
      have : (K : ℝ)⁻¹ * y + (K : ℝ)⁻¹ * G c i * x 2 = (K : ℝ)⁻¹ * (y + G c i * x 2) := by ring
      rw [this, abs_mul, abs_of_pos (inv_pos.2 hK'), inv_mul_le_iff₀ hK']
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul (g0 i) (hxi 2) (abs_nonneg _) zero_le_two
      nlinarith
    refine (pi_norm_le_iff_of_nonneg hR).2 fun i ↦ ?_
    rw [Real.norm_eq_abs]
    fin_cases i
    · have := key 0 _ (hxi 0)
      simpa [rM, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    · have := key 1 _ (hxi 1)
      simpa [rM, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    · have : |(K : ℝ)⁻¹ ^ 2 * x 2| ≤ R := by
        rw [abs_mul, abs_of_pos (by positivity), inv_pow, inv_mul_le_iff₀ (by positivity)]
        have k36 : (36 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
        have := hxi 2
        nlinarith [mul_le_mul_of_nonneg_right k36 hR]
      simpa [rM, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hchg := lintegral_matrix (rM G K c) hdet (F := (Metric.closedBall (0 : V) R).indicator
    fun y ↦ ‖Ext volume (Su (rφ φ G K c)) g y‖ₑ ^ (7 / 2 : ℝ))
    (Measurable.indicator (by fun_prop) hB)
  rw [lintegral_indicator hB, det_rM, abs_of_pos (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hK',
    ENNReal.ofReal_natCast] at hchg
  have hgnorm : ∫⁻ η, ‖g η‖ₑ ^ (7 / 2 : ℝ) = (K : ℝ≥0∞) ^ 2 * ∫⁻ ξ, ‖f ξ‖ₑ ^ (7 / 2 : ℝ) := by
    simp only [hg]
    rw [lintegral_af hK0 c (F := fun ξ ↦ ‖f' ξ‖ₑ ^ (7 / 2 : ℝ))
      (hf'A.meas.eNorm.pow_const _)]
    simp only [hf', enorm_modu]
  have hmain := hL _ _ hP g hgA
  rw [hchg, hgnorm] at hmain
  set I := ∫⁻ t, (Metric.closedBall (0 : V) R).indicator
    (fun y ↦ ‖Ext volume (Su (rφ φ G K c)) g y‖ₑ ^ (7 / 2 : ℝ)) ((rM G K c).mulVec t) with hI
  have hfirst : ∫⁻ x in Metric.closedBall 0 (2 * R), ‖Ext volume (Su φ) f (x + z)‖ₑ ^ (7 / 2 : ℝ) ≤
      (K : ℝ≥0∞)⁻¹ ^ 7 * I := by
    rw [← lintegral_indicator hB2, hI, ← lintegral_const_mul' _ _ (by simp [hKe0])]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Metric.closedBall (0 : V) (2 * R)
    · rw [indicator_of_mem hx, indicator_of_mem (hball x hx), ← Ext_modu, ← hf', hEg,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      refine le_of_eq ?_
      congr 1
      rw [← ENNReal.rpow_natCast]
      norm_num
    · rw [indicator_of_notMem hx]
      exact zero_le
  refine hfirst.trans ?_
  have hinv : (K : ℝ≥0∞)⁻¹ * K = 1 := ENNReal.inv_mul_cancel hKe0 hKet
  calc (K : ℝ≥0∞)⁻¹ ^ 7 * I = (K : ℝ≥0∞)⁻¹ ^ 3 * ((K : ℝ≥0∞)⁻¹ ^ 4 * I) := by ring
    _ ≤ (K : ℝ≥0∞)⁻¹ ^ 3 * (M * ((K : ℝ≥0∞) ^ 2 * ∫⁻ ξ, ‖f ξ‖ₑ ^ (7 / 2 : ℝ))) := by gcongr
    _ = ((K : ℝ≥0∞)⁻¹ * K) ^ 2 * ((K : ℝ≥0∞)⁻¹ * M * ∫⁻ ξ, ‖f ξ‖ₑ ^ (7 / 2 : ℝ)) := by ring
    _ = _ := by rw [hinv, one_pow, one_mul]

/-! ### The local extension estimate -/

/-- The `L^{7/2}` mass of a density. -/
private def mass (f : P → ℂ) : ℝ≥0∞ := ∫⁻ ξ, ‖f ξ‖ₑ ^ (7 / 2 : ℝ)

private theorem lintegral_Q0 {f : P → ℂ} (hf : Adm f) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ξ, ‖f ξ‖ₑ ^ q = ∫⁻ ξ in Q0, ‖f ξ‖ₑ ^ q := by
  rw [← lintegral_indicator measurableSet_Q0]
  refine lintegral_congr fun ξ ↦ ?_
  by_cases h : ξ ∈ Q0
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, hf.supp ξ h]
    simp [hq]

private theorem l1_le_mass {f : P → ℂ} (hf : Adm f) : ∫⁻ ξ, ‖f ξ‖ₑ ≤ mass f ^ (2 / 7 : ℝ) := by
  have h1 := lintegral_Q0 hf one_pos
  simp only [ENNReal.rpow_one] at h1
  have hj := jensen_weight (μ := volume.restrict Q0) (q := 7 / 2) (by norm_num) (a := fun _ ↦ 1)
    (b := fun ξ ↦ ‖f ξ‖ₑ) measurable_const hf.meas.eNorm
  simp only [one_mul, lintegral_const, Measure.restrict_apply_univ, volume_Q0, ENNReal.one_rpow,
    ← h1] at hj
  rw [← lintegral_Q0 hf (by norm_num)] at hj
  have := ENNReal.rpow_le_rpow hj (by norm_num : (0 : ℝ) ≤ 2 / 7)
  rw [← ENNReal.rpow_mul] at this
  norm_num at this
  rw [mass]
  norm_num
  exact this

private theorem l2_le_mass {f : P → ℂ} (hf : Adm f) : l2 f ≤ mass f ^ (2 / 7 : ℝ) := by
  have h1 := lintegral_Q0 hf two_pos
  simp only [ENNReal.rpow_ofNat] at h1
  have hj := jensen_weight (μ := volume.restrict Q0) (q := 7 / 4) (by norm_num) (a := fun _ ↦ 1)
    (b := fun ξ ↦ ‖f ξ‖ₑ ^ 2) measurable_const (hf.meas.eNorm.pow_const 2)
  simp only [one_mul, lintegral_const, Measure.restrict_apply_univ, volume_Q0, ENNReal.one_rpow,
    ← h1] at hj
  have e : ∀ x : ℝ≥0∞, (x ^ 2) ^ (7 / 4 : ℝ) = x ^ (7 / 2 : ℝ) := fun x ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp only [e] at hj
  rw [← lintegral_Q0 hf (by norm_num)] at hj
  have := ENNReal.rpow_le_rpow hj (by norm_num : (0 : ℝ) ≤ 2 / 7)
  rw [← ENNReal.rpow_mul] at this
  norm_num at this
  rw [mass, l2]
  norm_num
  exact this

private theorem mass_mono {f g : P → ℂ} (h : ∀ ξ, ‖f ξ‖ ≤ ‖g ξ‖) : mass f ≤ mass g := by
  refine lintegral_mono fun ξ ↦ ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h ξ)

private theorem mass_lt_top {f : P → ℂ} (hf : Adm f) : mass f < ⊤ := by
  obtain ⟨B, hB⟩ := hf.bdd
  rw [mass, lintegral_Q0 hf (by norm_num)]
  calc _ ≤ ∫⁻ _ in Q0, ENNReal.ofReal B ^ (7 / 2 : ℝ) := by
        refine lintegral_mono fun ξ ↦ ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hB ξ)
    _ < ⊤ := by
        rw [setLIntegral_const, volume_Q0, mul_one]
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top

/-- Eliminating one local average from an integral over a ball. -/
private theorem ca_elim {K : ℕ} (hK : 0 < K) {φ : P → ℝ} (hφ : Measurable φ) {f : P → ℂ}
    (hf : Adm f)
    {H : V → ℝ≥0∞} (hH : Measurable H) (Bs : Set V) (A : ℝ≥0∞)
    (h : ∀ v, ∫⁻ a in Bs, ‖Ext volume (Su φ) f (a + v)‖ₑ * H a ≤ A) :
    ∫⁻ a in Bs, ca K φ f a * H a ≤ ENNReal.ofReal Real.pi ^ 3 * A := by
  have mE := measurable_Ext_adm hφ hf
  have e : ∀ a, ca K φ f a * H a = ∫⁻ v, ENNReal.ofReal (K : ℝ)⁻¹ ^ 3 * ww ((K : ℝ)⁻¹ • v) *
      ‖Ext volume (Su φ) f (a + v)‖ₑ * H a := fun a ↦ by
    rw [ca, lintegral_mul_const _ (by fun_prop)]
  simp only [e]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop)), ← lintegral_kernel hK,
    ← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_mono fun v ↦ ?_
  simp only [mul_assoc]
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (ww_ne_top _)]
  gcongr
  exact h v

private theorem mem_TT {G : P → P} {K : ℕ} {t : Fin 3 → Fin 2 → ℤ} (ht : t ∈ TT G K) :
    (∀ j, t j ∈ grid K) ∧ trans G K t := by
  classical
  rw [TT, Finset.mem_filter, Fintype.mem_piFinset] at ht
  exact ht

/-- Transversality of the corners gives transversality of the cells. -/
private theorem trans_support {φ : P → ℝ} {G : P → P} (h : Phase φ G) {K : ℕ} (hK0 : 0 < K)
    {f : P → ℂ}
    (hf : Adm f) {t : Fin 3 → Fin 2 → ℤ} (ht : t ∈ TT G K) {ξ₀ ξ₁ ξ₂ : P}
    (h0 : pc K (t 0) f ξ₀ ≠ 0) (h1 : pc K (t 1) f ξ₁ ≠ 0) (h2 : pc K (t 2) f ξ₂ ≠ 0) :
    10 * (K : ℝ)⁻¹ ≤ |wd (G ξ₁ - G ξ₀) (G ξ₂ - G ξ₀)| := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  obtain ⟨htg, htr⟩ := mem_TT ht
  set q := (K : ℝ)⁻¹ with hq
  have hq0 : 0 < q := inv_pos.2 hKr
  have near : ∀ j ξ, pc K (t j) f ξ ≠ 0 → ξ ∈ Q0 ∧ ‖G ξ - G (pt K (t j))‖ ≤ 1001 / 1000 * q := by
    intro j ξ hξ
    have hξQ := hf.mem (pc_ne_zero hξ).2
    refine ⟨hξQ, (h.grad_upper hξQ (pt_mem hK0 (htg j))).trans ?_⟩
    gcongr
    exact cell_close_norm hK0 ((pc_ne_zero hξ).1.trans (cell_pt hK0 _).symm)
  obtain ⟨q0, n0⟩ := near 0 ξ₀ h0
  obtain ⟨q1, n1⟩ := near 1 ξ₁ h1
  obtain ⟨q2, n2⟩ := near 2 ξ₂ h2
  rw [trans] at htr
  have g01 := norm_sub_le_one (pt_mem hK0 (htg 1)) (pt_mem hK0 (htg 0))
  have b2 : ∀ i, |(G (pt K (t 1)) - G (pt K (t 0))) i| ≤ 1001 / 1000 := fun i ↦
    (h.grad_sub (pt_mem hK0 (htg 1)) (pt_mem hK0 (htg 0)) i).trans (by linarith)
  set g0 := G (pt K (t 0))
  set g1 := G (pt K (t 1))
  set g2 := G (pt K (t 2))
  have b1 : ∀ i, |(G ξ₂ - G ξ₀) i| ≤ 1001 / 1000 := fun i ↦ (h.grad_sub q2 q0 i).trans (by
    linarith [norm_sub_le_one q2 q0])
  have bd : ∀ x y x' y' : P, ‖x - x'‖ ≤ 1001 / 1000 * q → ‖y - y'‖ ≤ 1001 / 1000 * q →
      ∀ i, |((x - y) - (x' - y')) i| ≤ 2002 / 1000 * q := fun x y x' y' hx hy i ↦ by
    have e : ((x - y) - (x' - y')) i = (x - x') i - (y - y') i := by
      simp only [Pi.sub_apply]
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have := (abs_coord_le (x - x') i).trans hx
    have := (abs_coord_le (y - y') i).trans hy
    linarith
  have c1 := abs_wd_le (bd _ _ _ _ n1 n0) b1
  have c2 := abs_wd_le b2 (bd _ _ _ _ n2 n0)
  have e : wd (g1 - g0) (g2 - g0) = wd (G ξ₁ - G ξ₀) (G ξ₂ - G ξ₀) -
      wd ((G ξ₁ - G ξ₀) - (g1 - g0)) (G ξ₂ - G ξ₀) -
      wd (g1 - g0) ((G ξ₂ - G ξ₀) - (g2 - g0)) := by
    simp only [wd, Pi.sub_apply]
    ring
  rw [e] at htr
  have d1 := abs_sub (wd (G ξ₁ - G ξ₀) (G ξ₂ - G ξ₀) -
    wd ((G ξ₁ - G ξ₀) - (g1 - g0)) (G ξ₂ - G ξ₀)) (wd (g1 - g0) ((G ξ₂ - G ξ₀) - (g2 - g0)))
  have d2 := abs_sub (wd (G ξ₁ - G ξ₀) (G ξ₂ - G ξ₀))
    (wd ((G ξ₁ - G ξ₀) - (g1 - g0)) (G ξ₂ - G ξ₀))
  linarith

/-- The trilinear estimate for arbitrary translates of three transverse pieces. -/
private theorem broad_translates {ε : ℝ} (hε : 0 < ε) (K : ℕ) (hK : 10 ≤ K) : ∃ C :
    ℝ≥0, ∀ (φ : P → ℝ)
    (G : P → P) (_ : Phase φ G) (f : P → ℂ) (_ : Adm f) (t : Fin 3 → Fin 2 → ℤ)
    (_ : t ∈ TT G K) (R : ℝ) (_ : 1 ≤ R) (v : Fin 3 → V),
    ∫⁻ a in Metric.closedBall 0 R, ∏ j, ‖Ext volume (Su φ) (pc K (t j) f) (a + v j)‖ₑ ≤
      C * ENNReal.ofReal (R ^ ε) * mass f ^ (6 / 7 : ℝ) := by
  have hK0 : 0 < K := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  have hK10 : 10 * (K : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hKr]
    exact_mod_cast hK
  obtain ⟨C, hC⟩ := trilinear_caps (θ := 10 * (K : ℝ)⁻¹) (by positivity) hK10 hε
  refine ⟨C, fun φ G h f hf t ht R hR v ↦ ?_⟩
  have hcA : ∀ j, Adm (pc K (t j) f) := fun j ↦ hf.pc K _
  have hSu := measurable_Su h.meas
  have h1 := hC φ G h (fun j ↦ modu (Su φ) (v j) (pc K (t j) f)) (fun j ↦ (hcA j).modu hSu _)
    (fun ξ₀ ξ₁ ξ₂ h0 h1 h2 ↦ trans_support h hK0 hf ht (fun h ↦ h0 ((modu_eq_zero _ _ _ _).2 h))
      (fun h ↦ h1 ((modu_eq_zero _ _ _ _).2 h)) (fun h ↦ h2 ((modu_eq_zero _ _ _ _).2 h))) R hR
  simp only [Ext_modu] at h1
  refine h1.trans (mul_le_mul_right ?_ _)
  have h2 : ∀ j, l2 (modu (Su φ) (v j) (pc K (t j) f)) ≤ mass f ^ (2 / 7 : ℝ) := fun j ↦ by
    have : l2 (modu (Su φ) (v j) (pc K (t j) f)) = l2 (pc K (t j) f) := by
      simp only [l2, enorm_modu]
    rw [this]
    exact (l2_le_mass (hcA j)).trans
      (ENNReal.rpow_le_rpow (mass_mono (norm_pc_le _ _ _)) (by norm_num))
  refine (Finset.prod_le_prod fun j _ ↦ h2 j).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

/-- Averaging a trilinear estimate over translates. -/
private theorem prod_averages {K : ℕ} (hK : 0 < K) {φ : P → ℝ} (hφ : Measurable φ)
    {g : Fin 3 → P → ℂ}
    (hg : ∀ j, Adm (g j)) (Bs : Set V) (T : ℝ≥0∞) (h : ∀ v : Fin 3 → V,
      ∫⁻ a in Bs, ∏ j, ‖Ext volume (Su φ) (g j) (a + v j)‖ₑ ≤ T) :
    ∫⁻ a in Bs, ∏ j, ca K φ (g j) a ≤ (ENNReal.ofReal Real.pi ^ 3) ^ 3 * T := by
  set p3 : ℝ≥0∞ := ENNReal.ofReal Real.pi ^ 3
  have m1 := measurable_ca K hφ (hg 1)
  have m2 := measurable_ca K hφ (hg 2)
  have e0 := measurable_Ext_adm hφ (hg 0)
  have e1 := measurable_Ext_adm hφ (hg 1)
  simp only [Fin.prod_univ_three] at h ⊢
  have s1 : ∀ v0 v1, ∫⁻ a in Bs, ca K φ (g 2) a * (‖Ext volume (Su φ) (g 0) (a + v0)‖ₑ *
      ‖Ext volume (Su φ) (g 1) (a + v1)‖ₑ) ≤ p3 * T := fun v0 v1 ↦
    ca_elim hK hφ (hg 2) (by fun_prop) _ _ fun v2 ↦ by
      refine le_trans (le_of_eq ?_) (h ![v0, v1, v2])
      refine lintegral_congr fun a ↦ ?_
      simp only [Matrix.cons_val]
      ring
  have s2 : ∀ v0, ∫⁻ a in Bs, ca K φ (g 1) a * (‖Ext volume (Su φ) (g 0) (a + v0)‖ₑ *
      ca K φ (g 2) a) ≤ p3 * (p3 * T) := fun v0 ↦
    ca_elim hK hφ (hg 1) (by fun_prop) _ _ fun v1 ↦ by
      refine le_trans (le_of_eq ?_) (s1 v0 v1)
      exact lintegral_congr fun a ↦ by ring
  have s3 : ∫⁻ a in Bs, ca K φ (g 0) a * (ca K φ (g 1) a * ca K φ (g 2) a) ≤
      p3 * (p3 * (p3 * T)) :=
    ca_elim hK hφ (hg 0) (by fun_prop) _ _ fun v0 ↦ by
      refine le_trans (le_of_eq ?_) (s2 v0)
      exact lintegral_congr fun a ↦ by ring
  calc _ = ∫⁻ a in Bs, ca K φ (g 0) a * (ca K φ (g 1) a * ca K φ (g 2) a) :=
        lintegral_congr fun a ↦ mul_assoc _ _ _
    _ ≤ _ := s3.trans (le_of_eq (by ring))

/-- The transverse contribution. -/
private theorem broad_int {ε : ℝ} (hε : 0 < ε) (K : ℕ) (hK : 10 ≤ K) : ∃ C : ℝ≥0, ∀ (φ : P → ℝ)
    (G : P → P) (_ : Phase φ G) (f : P → ℂ) (_ : Adm f) (t : Fin 3 → Fin 2 → ℤ)
    (_ : t ∈ TT G K) (R : ℝ) (_ : 1 ≤ R),
    ∫⁻ a in Metric.closedBall 0 (2 * R), (∏ j, ca K φ (pc K (t j) f) a) ^ (7 / 6 : ℝ) ≤
      C * ENNReal.ofReal (R ^ ε) * mass f := by
  have hK0 : 0 < K := by omega
  obtain ⟨C, hC⟩ := broad_translates hε K hK
  set p3 : ℝ≥0∞ := ENNReal.ofReal Real.pi ^ 3 with hp3
  have hp3t : p3 ≠ ⊤ := by finiteness
  refine ⟨((p3 ^ 3) ^ (1 / 6 : ℝ) * p3 ^ 3 * (C * ENNReal.ofReal (2 ^ ε))).toNNReal,
    fun φ G h f hf t ht R hR ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (by finiteness)]
  set N := mass f with hN
  have hcA : ∀ j, Adm (pc K (t j) f) := fun j ↦ hf.pc K _
  have mc : ∀ j, Measurable (ca K φ (pc K (t j) f)) := fun j ↦ measurable_ca K h.meas (hcA j)
  have hcN : ∀ j a, ca K φ (pc K (t j) f) a ≤ p3 * N ^ (2 / 7 : ℝ) := fun j a ↦
    (ca_le hK0 _ _ _).trans (mul_le_mul_right ((l1_le_mass (hcA j)).trans
      (ENNReal.rpow_le_rpow (mass_mono (norm_pc_le _ _ _)) (by norm_num))) _)
  have hprod := prod_averages hK0 h.meas hcA _ _ (hC φ G h f hf t ht (2 * R) (by linarith))
  have hpt : ∀ a, (∏ j, ca K φ (pc K (t j) f) a) ^ (7 / 6 : ℝ) ≤
      (p3 ^ 3) ^ (1 / 6 : ℝ) * N ^ (1 / 7 : ℝ) * ∏ j, ca K φ (pc K (t j) f) a := by
    intro a
    have e : (7 / 6 : ℝ) = 1 / 6 + 1 := by norm_num
    rw [e, ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ENNReal.rpow_one]
    refine mul_le_mul_left ?_ _
    have : ∏ j, ca K φ (pc K (t j) f) a ≤ p3 ^ 3 * N ^ (6 / 7 : ℝ) := by
      refine (Finset.prod_le_prod fun j _ ↦ hcN j a).trans (le_of_eq ?_)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
      congr 1
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    refine (ENNReal.rpow_le_rpow this (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  refine (lintegral_mono hpt).trans ?_
  have mprod : Measurable fun a ↦ ∏ j, ca K φ (pc K (t j) f) a := by fun_prop
  rw [lintegral_const_mul _ mprod]
  refine (mul_le_mul_right hprod _).trans (le_of_eq ?_)
  have e1 : N = N ^ (1 / 7 : ℝ) * N ^ (6 / 7 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ENNReal.ofReal ((2 * R) ^ ε) = ENNReal.ofReal (2 ^ ε) * ENNReal.ofReal (R ^ ε) := by
    rw [Real.mul_rpow (by norm_num) (by linarith), ENNReal.ofReal_mul (by positivity)]
  rw [e2]
  calc _ = (p3 ^ 3) ^ (1 / 6 : ℝ) * p3 ^ 3 * (C * ENNReal.ofReal (2 ^ ε)) *
        ENNReal.ofReal (R ^ ε) * (N ^ (1 / 7 : ℝ) * N ^ (6 / 7 : ℝ)) := by ring
    _ = _ := by rw [← e1]

/-- Averaging an integral over a ball over small translates. -/
private theorem ball_average {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) {g : V → ℝ≥0∞} (hg : Measurable g)
    :
    ENNReal.ofReal (2 * r) ^ 3 * ∫⁻ x in Metric.closedBall 0 R, g x ≤
      ∫⁻ a in Metric.closedBall 0 (2 * R), ∫⁻ v in Metric.closedBall 0 r, g (a + v) := by
  have hB : ∀ s : ℝ, MeasurableSet (Metric.closedBall (0 : V) s) := fun s ↦
    Metric.isClosed_closedBall.measurableSet
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop)), ← volume_ball (0 : V) hr,
    mul_comm, ← setLIntegral_const]
  refine setLIntegral_mono' (hB r) fun v hv ↦ ?_
  rw [← lintegral_indicator (hB R), ← lintegral_indicator (hB (2 * R)), lintegral_shift _ v]
  refine lintegral_mono fun a ↦ ?_
  by_cases ha : a + v ∈ Metric.closedBall (0 : V) R
  · rw [indicator_of_mem ha, indicator_of_mem]
    rw [mem_closedBall_zero_iff] at ha hv ⊢
    have := norm_sub_le (a + v) v
    rw [add_sub_cancel_right] at this
    linarith
  · rw [indicator_of_notMem ha]
    exact zero_le

/-- The pointwise dichotomy between one coarse cell and two separated coarse cells. -/
private theorem dichotomy {K1 : ℕ} (hK1 : 0 < K1) (z : (Fin 2 → ℤ) → ℂ) :
    ‖∑ s ∈ grid K1, z s‖ₑ ^ (7 / 2 : ℝ) ≤
      18 ^ (7 / 2 : ℝ) * ∑ s ∈ grid K1, ‖z s‖ₑ ^ (7 / 2 : ℝ) +
      ((2 * K1 ^ 2 : ℕ) : ℝ≥0∞) ^ (7 / 2 : ℝ) *
        ∑ p ∈ (grid K1 ×ˢ grid K1).filter (fun p ↦ ¬ nearc 1 p.1 p.2),
          (‖z p.1‖ₑ * ‖z p.2‖ₑ) ^ (7 / 4 : ℝ) := by
  have hne : (grid K1).Nonempty := ⟨_, cell_mem_grid hK1 zero_mem_Q0⟩
  obtain ⟨s0, hs0, hmax⟩ := Finset.exists_max_image (grid K1) (fun s ↦ ‖z s‖) hne
  set F := ∑ s ∈ grid K1, z s with hF
  have hK1r : (1 : ℝ) ≤ K1 := by exact_mod_cast hK1
  have conv : ∀ {x y : ℂ} {c : ℕ}, ‖x‖ ≤ c * ‖y‖ → ‖x‖ₑ ≤ c * ‖y‖ₑ := by
    intro x y c h
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg c)]
    exact ENNReal.ofReal_le_ofReal h
  by_cases hc : ∃ s ∈ grid K1, ¬ nearc 1 s0 s ∧ ‖F‖ ≤ (2 * K1 ^ 2 : ℕ) * ‖z s‖
  · obtain ⟨s, hs, hfar, hle⟩ := hc
    refine le_trans ?_ le_add_self
    have hle0 : ‖F‖ ≤ (2 * K1 ^ 2 : ℕ) * ‖z s0‖ :=
      hle.trans (mul_le_mul_of_nonneg_left (hmax s hs) (Nat.cast_nonneg _))
    have h1 : ‖F‖ₑ ^ 2 ≤ (((2 * K1 ^ 2 : ℕ) : ℝ≥0∞) ^ 2) * (‖z s0‖ₑ * ‖z s‖ₑ) := by
      calc ‖F‖ₑ ^ 2 = ‖F‖ₑ * ‖F‖ₑ := sq _
        _ ≤ (((2 * K1 ^ 2 : ℕ) : ℝ≥0∞) * ‖z s0‖ₑ) * (((2 * K1 ^ 2 : ℕ) : ℝ≥0∞) * ‖z s‖ₑ) :=
            mul_le_mul' (conv hle0) (conv hle)
        _ = _ := by ring
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 7 / 4)
    have e : ∀ x : ℝ≥0∞, (x ^ 2) ^ (7 / 4 : ℝ) = x ^ (7 / 2 : ℝ) := fun x ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e, e] at h2
    refine h2.trans (mul_le_mul_right ?_ _)
    exact Finset.single_le_sum (f := fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦
      (‖z p.1‖ₑ * ‖z p.2‖ₑ) ^ (7 / 4 : ℝ)) (fun _ _ ↦ zero_le)
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs0, hs⟩, hfar⟩ :
        (s0, s) ∈ (grid K1 ×ˢ grid K1).filter fun p ↦ ¬ nearc 1 p.1 p.2)
  · push Not at hc
    refine le_trans ?_ le_self_add
    have hle : ‖F‖ ≤ (18 : ℕ) * ‖z s0‖ := by
      have h1 : ‖F‖ ≤ ∑ s ∈ grid K1, ‖z s‖ := norm_sum_le _ _
      rw [← Finset.sum_filter_add_sum_filter_not (grid K1) (nearc 1 s0)] at h1
      have h2 : ∑ s ∈ (grid K1).filter (nearc 1 s0), ‖z s‖ ≤ 9 * ‖z s0‖ := by
        refine (Finset.sum_le_card_nsmul _ _ ‖z s0‖ fun s hs ↦
          hmax s (Finset.mem_filter.1 hs).1).trans ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have := card_nearc 1 (grid K1) s0
        norm_num at this
        exact_mod_cast this
      have h3 : ∑ s ∈ (grid K1).filter (fun s ↦ ¬ nearc 1 s0 s), ‖z s‖ ≤ 1 / 2 * ‖F‖ := by
        have hb : ∀ s ∈ (grid K1).filter (fun s ↦ ¬ nearc 1 s0 s),
            ‖z s‖ ≤ ‖F‖ / (2 * K1 ^ 2) := by
          intro s hs
          have hs' := Finset.mem_filter.1 hs
          have := hc s hs'.1 hs'.2
          rw [le_div_iff₀ (by positivity)]
          push_cast at this
          linarith
        refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
        rw [nsmul_eq_mul]
        have hcd : (((grid K1).filter (fun s ↦ ¬ nearc 1 s0 s)).card : ℝ) ≤ K1 ^ 2 := by
          have := (Finset.card_filter_le (grid K1) (fun s ↦ ¬ nearc 1 s0 s)).trans (card_grid K1).le
          exact_mod_cast this
        calc _ ≤ (K1 : ℝ) ^ 2 * (‖F‖ / (2 * K1 ^ 2)) := by gcongr
          _ = _ := by field_simp
      push_cast
      linarith
    have h1 := ENNReal.rpow_le_rpow (conv hle) (by norm_num : (0 : ℝ) ≤ 7 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h1
    refine h1.trans (mul_le_mul' (le_of_eq (by norm_num)) ?_)
    exact Finset.single_le_sum (f := fun s ↦ ‖z s‖ₑ ^ (7 / 2 : ℝ)) (fun _ _ ↦ zero_le) hs0

/-- The integrated local averages of one fine piece. -/
private theorem fine_int {R : ℝ} (hR : 0 ≤ R) {M : ℝ≥0∞} (hL : Loc R M) {φ : P → ℝ} {G : P → P}
    (h : Phase φ G) {K : ℕ} (hK : 6 ≤ K) {f : P → ℂ} (hf : Adm f) (m : Fin 2 → ℤ) :
    ∫⁻ a in Metric.closedBall 0 (2 * R), ca K φ (pc K m f) a ^ (7 / 2 : ℝ) ≤
      (ENNReal.ofReal Real.pi ^ 3) ^ (7 / 2 : ℝ) * ((K : ℝ≥0∞)⁻¹ * M * mass (pc K m f)) := by
  have hK0 : 0 < K := by omega
  have mE := measurable_Ext_adm h.meas (hf.pc K m)
  set p3 : ℝ≥0∞ := ENNReal.ofReal Real.pi ^ 3 with hp3
  have hp3t : p3 ≠ ⊤ := by finiteness
  set B := (K : ℝ≥0∞)⁻¹ * M * mass (pc K m f) with hB
  have hres : ∀ v, ∫⁻ a in Metric.closedBall 0 (2 * R),
      ‖Ext volume (Su φ) (pc K m f) (a + v)‖ₑ ^ (7 / 2 : ℝ) ≤ B := fun v ↦
    rescale_loc hR hL h hK (hf.pc K m) (fun ξ hξ ↦ (pc_ne_zero hξ).1) v
  calc _ ≤ ∫⁻ a in Metric.closedBall 0 (2 * R), p3 ^ (5 / 2 : ℝ) *
        ∫⁻ v, ENNReal.ofReal (K : ℝ)⁻¹ ^ 3 * ww ((K : ℝ)⁻¹ • v) *
          ‖Ext volume (Su φ) (pc K m f) (a + v)‖ₑ ^ (7 / 2 : ℝ) :=
        lintegral_mono fun a ↦ ca_rpow_le hK0 h.meas (hf.pc K m) a
    _ = p3 ^ (5 / 2 : ℝ) * ∫⁻ v, ENNReal.ofReal (K : ℝ)⁻¹ ^ 3 * ww ((K : ℝ)⁻¹ • v) *
          ∫⁻ a in Metric.closedBall 0 (2 * R),
            ‖Ext volume (Su φ) (pc K m f) (a + v)‖ₑ ^ (7 / 2 : ℝ) := by
        rw [lintegral_const_mul' _ _ (by finiteness),
          lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
        congr 1
        refine lintegral_congr fun v ↦ ?_
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by finiteness) (ww_ne_top _))]
    _ ≤ p3 ^ (5 / 2 : ℝ) * ∫⁻ v, ENNReal.ofReal (K : ℝ)⁻¹ ^ 3 * ww ((K : ℝ)⁻¹ • v) * B := by
        gcongr with v
        exact hres v
    _ = p3 ^ (5 / 2 : ℝ) * p3 * B := by
        rw [lintegral_mul_const _ (by fun_prop), lintegral_kernel hK0, ← hp3, mul_assoc]
    _ = _ := by
        congr 1
        conv_lhs => rw [← ENNReal.rpow_one p3, ← ENNReal.rpow_mul]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num

/-- The bilinear contribution of two separated coarse cells. -/
private theorem bilinear_int {ε : ℝ} (hε : 0 < ε) : ∃ B1 : ℕ → ℝ≥0, ∀ (K1 K' : ℕ) (_ : 0 < K1)
    (_ : 0 < K') (_ : 50000 * K1 ^ 2 ≤ K1 * K'), ∃ B2 : ℝ≥0, ∀ (φ : P → ℝ) (G : P → P)
    (_ : Phase φ G) (f : P → ℂ) (_ : Adm f) (s1 s2 : Fin 2 → ℤ) (_ : ¬ nearc 1 s1 s2) (R : ℝ)
    (_ : ((K1 * K' : ℕ) : ℝ) ≤ R) (M : ℝ≥0∞) (_ : Loc R M),
    ∫⁻ x in Metric.closedBall 0 R, (‖Ext volume (Su φ) (pc K1 s1 f) x‖ₑ *
        ‖Ext volume (Su φ) (pc K1 s2 f) x‖ₑ) ^ (7 / 4 : ℝ) ≤
      (B1 K1 * (((K1 * K' : ℕ) : ℝ≥0∞) ^ (3 / 4 : ℝ) * ((K1 * K' : ℕ) : ℝ≥0∞)⁻¹) * M +
        B2 * ENNReal.ofReal (R ^ ε)) * mass f := by
  obtain ⟨B1, hB1⟩ := local_ineq
  set p : ℝ≥0∞ := (ENNReal.ofReal Real.pi ^ 3) ^ (7 / 2 : ℝ) with hp
  have hpt : p ≠ ⊤ := by finiteness
  refine ⟨fun K1 ↦ B1 K1 * p.toNNReal, fun K1 K' hK1 hK' hbig ↦ ?_⟩
  obtain ⟨B2, hB2⟩ := hB1 K1 K' hK1 hK' hbig
  set K := K1 * K' with hKdef
  have hK : 0 < K := Nat.mul_pos hK1 hK'
  have hK10 : 10 ≤ K := by
    have := Nat.pow_pos (n := 2) hK1
    linarith
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨C, hC⟩ := broad_int hε K hK10
  refine ⟨B2 * ((K ^ 2) ^ 3 : ℕ) * C, fun φ G h f hf s1 s2 hfar R hKR M hL ↦ ?_⟩
  have hR1 : 1 ≤ R := le_trans (by exact_mod_cast hK) hKR
  have mE := fun s ↦ measurable_Ext_adm h.meas (hf.pc K1 s)
  have mc := fun m ↦ measurable_ca K h.meas (hf.pc K m)
  set g : V → ℝ≥0∞ := fun x ↦ (‖Ext volume (Su φ) (pc K1 s1 f) x‖ₑ *
    ‖Ext volume (Su φ) (pc K1 s2 f) x‖ₑ) ^ (7 / 4 : ℝ) with hg
  have mg : Measurable g := by
    have := mE s1
    have := mE s2
    fun_prop
  set y := ENNReal.ofReal (K : ℝ) with hy
  have hy0 : y ^ 3 ≠ 0 := by simp [hy, hK.ne']
  have hyt : y ^ 3 ≠ ⊤ := by simp [hy]
  have h1 := ball_average (R := R) (r := (K : ℝ) / 2) (by positivity) (by linarith) mg
  rw [show 2 * ((K : ℝ) / 2) = K by ring] at h1
  refine (ENNReal.mul_le_mul_iff_right hy0 hyt).1 (h1.trans ?_)
  have mTT : ∀ t : Fin 3 → Fin 2 → ℤ,
      Measurable fun a ↦ (∏ j, ca K φ (pc K (t j) f) a) ^ (7 / 6 : ℝ) := fun t ↦ by
    have := fun j ↦ mc (t j)
    fun_prop
  have mS : ∀ m, Measurable fun a ↦ ca K φ (pc K m f) a ^ (7 / 2 : ℝ) := fun m ↦
    (mc m).pow_const _
  have i1 : ∫⁻ a in Metric.closedBall 0 (2 * R), ∑ m ∈ grid K, ca K φ (pc K m f) a ^ (7 / 2 : ℝ) ≤
      p * ((K : ℝ≥0∞)⁻¹ * M * mass f) := by
    rw [lintegral_finsetSum _ fun m _ ↦ mS m]
    refine (Finset.sum_le_sum fun m _ ↦ fine_int (by linarith) hL h (by omega) hf m).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine le_of_eq ?_
    congr 2
    exact sum_lintegral_pc hK hf (G := fun z ↦ ‖z‖ₑ ^ (7 / 2 : ℝ)) (by fun_prop) (by norm_num)
  have i2 : ∫⁻ a in Metric.closedBall 0 (2 * R), ∑ t ∈ TT G K,
      (∏ j, ca K φ (pc K (t j) f) a) ^ (7 / 6 : ℝ) ≤
        ((K ^ 2) ^ 3 : ℕ) * (C * ENNReal.ofReal (R ^ ε) * mass f) := by
    rw [lintegral_finsetSum _ fun t _ ↦ mTT t]
    refine (Finset.sum_le_card_nsmul _ _ _ fun t ht ↦ hC φ G h f hf t ht R hR1).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_left ?_ _
    have : (TT G K).card ≤ (K ^ 2) ^ 3 := by
      classical
      rw [TT]
      refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
      rw [Fintype.card_piFinset]
      simp [card_grid]
    exact_mod_cast this
  have msum1 : Measurable fun a ↦ ∑ m ∈ grid K, ca K φ (pc K m f) a ^ (7 / 2 : ℝ) :=
    Finset.measurable_sum _ fun m _ ↦ mS m
  have msum2 : Measurable fun a ↦ ∑ t ∈ TT G K, (∏ j, ca K φ (pc K (t j) f) a) ^ (7 / 6 : ℝ) :=
    Finset.measurable_sum _ fun t _ ↦ mTT t
  calc _ ≤ ∫⁻ a in Metric.closedBall 0 (2 * R), y ^ 3 * (B1 K1 * (K : ℝ≥0∞) ^ (3 / 4 : ℝ) *
          ∑ m ∈ grid K, ca K φ (pc K m f) a ^ (7 / 2 : ℝ) +
            B2 * ∑ t ∈ TT G K, (∏ j, ca K φ (pc K (t j) f) a) ^ (7 / 6 : ℝ)) :=
        lintegral_mono fun a ↦ hB2 φ G h f hf s1 s2 hfar a
    _ = y ^ 3 * (B1 K1 * (K : ℝ≥0∞) ^ (3 / 4 : ℝ) * (∫⁻ a in Metric.closedBall 0 (2 * R),
          ∑ m ∈ grid K, ca K φ (pc K m f) a ^ (7 / 2 : ℝ)) +
            B2 * ∫⁻ a in Metric.closedBall 0 (2 * R),
              ∑ t ∈ TT G K, (∏ j, ca K φ (pc K (t j) f) a) ^ (7 / 6 : ℝ)) := by
        rw [lintegral_const_mul' _ _ hyt, lintegral_add_left (msum1.const_mul _),
          lintegral_const_mul _ msum1, lintegral_const_mul _ msum2]
    _ ≤ y ^ 3 * (B1 K1 * (K : ℝ≥0∞) ^ (3 / 4 : ℝ) * (p * ((K : ℝ≥0∞)⁻¹ * M * mass f)) +
            B2 * (((K ^ 2) ^ 3 : ℕ) * (C * ENNReal.ofReal (R ^ ε) * mass f))) := by gcongr
    _ = _ := by
        push_cast
        rw [ENNReal.coe_toNNReal hpt]
        ring

/-- The self-improving inequality for the local constants. -/
private theorem loc_improve {ε : ℝ} (hε : 0 < ε) : ∃ (K : ℕ) (C : ℝ≥0), 0 < K ∧ ∀ (R : ℝ)
    (_ : (K : ℝ) ≤ R) (M : ℝ≥0∞) (_ : Loc R M), Loc R (2⁻¹ * M + C * ENNReal.ofReal (R ^ ε)) := by
  obtain ⟨B1, hB1⟩ := bilinear_int hε
  -- the coarse scale
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℕ, K1 = 4 * 18 ^ 4 := ⟨_, rfl⟩
  have hK1 : 0 < K1 := by
    rw [hK1def]
    norm_num
  have hK16 : 6 ≤ K1 := by
    rw [hK1def]
    norm_num
  set D : ℝ≥0∞ := ((2 * K1 ^ 2 : ℕ) : ℝ≥0∞) ^ (7 / 2 : ℝ) * ((K1 ^ 2 * K1 ^ 2 : ℕ) : ℝ≥0∞) with hD
  have hDt : D ≠ ⊤ := by finiteness
  -- the fine scale
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * (D * B1 K1)).toReal
  have hn' : 4 * (D * B1 K1) ≤ n := by
    rw [← ENNReal.ofReal_natCast]
    exact (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (Nat.cast_nonneg n)).2 hn.le
  set k := n + 50000 * K1 with hk
  set K' := k ^ 4 with hK'def
  have hkpos : 0 < k := by omega
  have hK' : 0 < K' := Nat.pow_pos hkpos
  have hbig : 50000 * K1 ^ 2 ≤ K1 * K' := by
    have h1 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    calc 50000 * K1 ^ 2 = K1 * (50000 * K1) := by ring
      _ ≤ K1 * K' := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨B2, hB2⟩ := hB1 K1 K' hK1 hK' hbig
  set K := K1 * K' with hKdef
  have hK : 0 < K := Nat.mul_pos hK1 hK'
  refine ⟨K, D.toNNReal * B2, hK, fun R hR M hL φ G h f hf ↦ ?_⟩
  have hR0 : 0 ≤ R := (Nat.cast_nonneg K).trans hR
  have mE := fun s ↦ measurable_Ext_adm h.meas (hf.pc K1 s)
  set E : (Fin 2 → ℤ) → V → ℂ := fun s ↦ Ext volume (Su φ) (pc K1 s f) with hE
  have hsplit : ∀ x, Ext volume (Su φ) f x = ∑ s ∈ grid K1, E s x := by
    intro x
    rw [hE, ← Ext_sum _ _ (measurable_Su h.meas) fun s _ ↦ (hf.pc K1 s).integrable]
    simp only [sum_pc hK1 hf.supp]
  set pairs := (grid K1 ×ˢ grid K1).filter (fun p ↦ ¬ nearc 1 p.1 p.2) with hpairs
  set A : ℝ≥0∞ := B1 K1 * ((K : ℝ≥0∞) ^ (3 / 4 : ℝ) * (K : ℝ≥0∞)⁻¹) * M +
    B2 * ENNReal.ofReal (R ^ ε) with hA
  have j1 : ∑ s ∈ grid K1, ∫⁻ x in Metric.closedBall 0 R, ‖E s x‖ₑ ^ (7 / 2 : ℝ) ≤
      (K1 : ℝ≥0∞)⁻¹ * M * mass f := by
    have hone : ∀ s ∈ grid K1, ∫⁻ x in Metric.closedBall 0 R, ‖E s x‖ₑ ^ (7 / 2 : ℝ) ≤
        (K1 : ℝ≥0∞)⁻¹ * M * mass (pc K1 s f) := by
      intro s _
      have := rescale_loc hR0 hL h (K := K1) hK16 (hf.pc K1 s)
        (fun ξ hξ ↦ (pc_ne_zero hξ).1) 0
      simp only [add_zero] at this
      exact (lintegral_mono_set (Metric.closedBall_subset_closedBall (by linarith))).trans this
    refine (Finset.sum_le_sum hone).trans ?_
    rw [← Finset.mul_sum]
    refine le_of_eq ?_
    congr 1
    exact sum_lintegral_pc hK1 hf (G := fun z ↦ ‖z‖ₑ ^ (7 / 2 : ℝ)) (by fun_prop) (by norm_num)
  have j2 : ∑ p ∈ pairs, ∫⁻ x in Metric.closedBall 0 R,
      (‖E p.1 x‖ₑ * ‖E p.2 x‖ₑ) ^ (7 / 4 : ℝ) ≤ ((K1 ^ 2 * K1 ^ 2 : ℕ) : ℝ≥0∞) * (A * mass f) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun p hp ↦
      hB2 φ G h f hf p.1 p.2 (Finset.mem_filter.1 hp).2 R hR M hL).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_left ?_ _
    have : pairs.card ≤ K1 ^ 2 * K1 ^ 2 := by
      refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
      rw [Finset.card_product, card_grid]
    exact_mod_cast this
  have main : ∫⁻ x in Metric.closedBall 0 R, ‖Ext volume (Su φ) f x‖ₑ ^ (7 / 2 : ℝ) ≤
      18 ^ (7 / 2 : ℝ) * ((K1 : ℝ≥0∞)⁻¹ * M * mass f) + D * (A * mass f) := by
    calc _ ≤ ∫⁻ x in Metric.closedBall 0 R, (18 ^ (7 / 2 : ℝ) *
            ∑ s ∈ grid K1, ‖E s x‖ₑ ^ (7 / 2 : ℝ) + ((2 * K1 ^ 2 : ℕ) : ℝ≥0∞) ^ (7 / 2 : ℝ) *
              ∑ p ∈ pairs, (‖E p.1 x‖ₑ * ‖E p.2 x‖ₑ) ^ (7 / 4 : ℝ)) := by
          refine lintegral_mono fun x ↦ ?_
          rw [hsplit]
          exact dichotomy hK1 fun s ↦ E s x
      _ = 18 ^ (7 / 2 : ℝ) * (∑ s ∈ grid K1, ∫⁻ x in Metric.closedBall 0 R,
            ‖E s x‖ₑ ^ (7 / 2 : ℝ)) + ((2 * K1 ^ 2 : ℕ) : ℝ≥0∞) ^ (7 / 2 : ℝ) *
              ∑ p ∈ pairs, ∫⁻ x in Metric.closedBall 0 R,
                (‖E p.1 x‖ₑ * ‖E p.2 x‖ₑ) ^ (7 / 4 : ℝ) := by
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
            lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ fun s _ ↦ by fun_prop,
            lintegral_finsetSum _ fun p _ ↦ by fun_prop]
      _ ≤ 18 ^ (7 / 2 : ℝ) * ((K1 : ℝ≥0∞)⁻¹ * M * mass f) +
            ((2 * K1 ^ 2 : ℕ) : ℝ≥0∞) ^ (7 / 2 : ℝ) *
              (((K1 ^ 2 * K1 ^ 2 : ℕ) : ℝ≥0∞) * (A * mass f)) := by gcongr
      _ = _ := by
          rw [hD]
          ring
  -- the two gains
  have g1 : (18 : ℝ≥0∞) ^ (7 / 2 : ℝ) * (K1 : ℝ≥0∞)⁻¹ ≤ 4⁻¹ := by
    have h1 : (18 : ℝ≥0∞) ^ (7 / 2 : ℝ) ≤ 18 ^ 4 := by
      rw [← ENNReal.rpow_natCast]
      exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (K1 : ℝ≥0∞)⁻¹ = 4⁻¹ * (18 ^ 4)⁻¹ := by
      have h3 : (K1 : ℝ≥0∞) = 4 * 18 ^ 4 := by
        rw [hK1def]
        norm_num
      rw [h3, ENNReal.mul_inv (by norm_num) (by norm_num)]
    calc _ ≤ (18 : ℝ≥0∞) ^ 4 * (4⁻¹ * (18 ^ 4)⁻¹) := by
          rw [h2]
          gcongr
      _ = 4⁻¹ * ((18 : ℝ≥0∞) ^ 4 * (18 ^ 4)⁻¹) := by ring
      _ = 4⁻¹ := by rw [ENNReal.mul_inv_cancel (by norm_num) (by finiteness), mul_one]
  have g2 : D * (B1 K1 * ((K : ℝ≥0∞) ^ (3 / 4 : ℝ) * (K : ℝ≥0∞)⁻¹)) ≤ 4⁻¹ := by
    have hKe0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK.ne'
    have hKet : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
    have hke0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hkpos.ne'
    have hket : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
    have e1 : (K : ℝ≥0∞) ^ (3 / 4 : ℝ) * (K : ℝ≥0∞)⁻¹ = ((K : ℝ≥0∞) ^ (1 / 4 : ℝ))⁻¹ := by
      rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ hKe0 hKet, ← ENNReal.rpow_neg]
      norm_num
    have e2 : (k : ℝ≥0∞) ≤ (K : ℝ≥0∞) ^ (1 / 4 : ℝ) := by
      have h1 : (k : ℝ≥0∞) ^ 4 ≤ K := by
        have : k ^ 4 ≤ K := Nat.le_mul_of_pos_left _ hK1
        exact_mod_cast this
      have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h2
      norm_num at h2
      norm_num
      exact h2
    have e3 : 4 * (D * B1 K1) ≤ k := hn'.trans (by exact_mod_cast Nat.le_add_right n _)
    calc _ ≤ D * (B1 K1 * (k : ℝ≥0∞)⁻¹) := by
          rw [e1]
          gcongr
      _ = 4⁻¹ * (4 * (D * B1 K1)) * (k : ℝ≥0∞)⁻¹ := by
          rw [← mul_assoc (4⁻¹ : ℝ≥0∞) 4, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
            one_mul]
          ring
      _ ≤ 4⁻¹ * k * (k : ℝ≥0∞)⁻¹ := by gcongr
      _ = 4⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hke0 hket, mul_one]
  have half : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  refine main.trans ?_
  calc _ = (18 ^ (7 / 2 : ℝ) * (K1 : ℝ≥0∞)⁻¹ * M + D * (B1 K1 * ((K : ℝ≥0∞) ^ (3 / 4 : ℝ) *
          (K : ℝ≥0∞)⁻¹)) * M + D * B2 * ENNReal.ofReal (R ^ ε)) * mass f := by
        rw [hA]
        ring
    _ ≤ (4⁻¹ * M + 4⁻¹ * M + D * B2 * ENNReal.ofReal (R ^ ε)) * mass f := by gcongr
    _ = _ := by
        rw [← add_mul, half]
        push_cast
        rw [ENNReal.coe_toNNReal hDt]
        rfl

/-- The local extension estimate with an arbitrarily small power loss. -/
private theorem local_estimate {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ≥0, ∀ R : ℝ, 1 ≤ R →
    Loc R (C * ENNReal.ofReal (R ^ ε)) := by
  obtain ⟨K, C, hK, hC⟩ := loc_improve hε
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  -- large radii
  have large : ∀ R : ℝ, (K : ℝ) ≤ R → Loc R (2 * (C * ENNReal.ofReal (R ^ ε))) := by
    intro R hR φ G h f hf
    have hR0 : 0 < R := hKr.trans_le hR
    set A := C * ENNReal.ofReal (R ^ ε) with hA
    set M0 := ENNReal.ofReal (2 * R) ^ 3 with hM0
    have h0 : Loc R M0 := by
      intro φ G h f hf
      calc _ ≤ ∫⁻ _ in Metric.closedBall (0 : V) R, mass f := by
            refine lintegral_mono fun x ↦ ?_
            have h1 := (enorm_Ext_le volume (Su φ) f x).trans (l1_le_mass hf)
            have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 7 / 2)
            rw [← ENNReal.rpow_mul] at h2
            norm_num at h2
            norm_num
            exact h2
        _ = M0 * mass f := by rw [setLIntegral_const, volume_ball _ hR0, mul_comm]
    have hk : ∀ k : ℕ, Loc R (2⁻¹ ^ k * M0 + 2 * A) := by
      intro k
      induction k with
      | zero =>
        intro φ G h f hf
        refine (h0 φ G h f hf).trans (mul_le_mul_left ?_ _)
        rw [pow_zero, one_mul]
        exact le_self_add
      | succ k ih =>
        have := hC R hR _ ih
        have e : (2 : ℝ≥0∞)⁻¹ * (2⁻¹ ^ k * M0 + 2 * A) + A = 2⁻¹ ^ (k + 1) * M0 + 2 * A := by
          rw [mul_add, ← mul_assoc, ← pow_succ', ← mul_assoc,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, add_assoc, ← two_mul]
        rwa [← hA, e] at this
    have hlim : Filter.Tendsto (fun k : ℕ ↦ (2⁻¹ ^ k * M0 + 2 * A) * mass f) Filter.atTop
        (nhds ((0 * M0 + 2 * A) * mass f)) := by
      have t1 : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ k) Filter.atTop (nhds 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      have hM0t : M0 ≠ ⊤ := by finiteness
      exact ENNReal.Tendsto.mul_const ((ENNReal.Tendsto.mul_const t1 (Or.inr hM0t)).add_const _)
        (Or.inr (mass_lt_top hf).ne)
    rw [zero_mul, zero_add] at hlim
    exact ge_of_tendsto' hlim fun k ↦ hk k φ G h f hf
  refine ⟨2 * C * ((K : ℝ) ^ ε).toNNReal, fun R hR φ G h f hf ↦ ?_⟩
  have hKe : (1 : ℝ) ≤ (K : ℝ) ^ ε := Real.one_le_rpow hK1 hε.le
  have hRe : (1 : ℝ) ≤ R ^ ε := Real.one_le_rpow hR hε.le
  have hKe' : ((((K : ℝ) ^ ε).toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((K : ℝ) ^ ε) := rfl
  push_cast
  rw [hKe']
  rcases le_total (K : ℝ) R with hKR | hKR
  · refine (large R hKR φ G h f hf).trans (mul_le_mul_left ?_ _)
    calc 2 * (C * ENNReal.ofReal (R ^ ε)) = 2 * C * 1 * ENNReal.ofReal (R ^ ε) := by ring
      _ ≤ _ := by
          gcongr
          rw [ENNReal.one_le_ofReal]
          exact hKe
  · refine (lintegral_mono_set (Metric.closedBall_subset_closedBall hKR)).trans
      ((large K le_rfl φ G h f hf).trans (mul_le_mul_left ?_ _))
    calc 2 * (C * ENNReal.ofReal ((K : ℝ) ^ ε)) =
          2 * C * ENNReal.ofReal ((K : ℝ) ^ ε) * 1 := by ring
      _ ≤ _ := by
          gcongr
          rw [ENNReal.one_le_ofReal]
          exact hRe

section VanDerCorput

open intervalIntegral

/-! ### Van der Corput estimates -/

private theorem norm_integral_ee_le {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ‖∫ t in a..b, ee (u t)‖ ≤ b - a := by
  have := norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1) (f := fun t ↦ ee (u t))
    fun t _ ↦ (norm_ee _).le
  rwa [one_mul, abs_of_nonneg (by linarith)] at this

/-- First derivative test. -/
private theorem vdc_first {u u' u'' : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (h1 : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t) (h2 : ∀ t ∈ Icc a b, HasDerivAt u' (u'' t) t)
    (hsign : ∀ t ∈ Icc a b, 0 ≤ u'' t) (hbd : ∀ t ∈ Icc a b, lam ≤ |u' t|) :
    ‖∫ t in a..b, ee (u t)‖ ≤ 1 / lam := by
  have hu'c : ContinuousOn u' (Icc a b) := fun t ht ↦ (h2 t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn u' (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hu'c
      (fun t ht ↦ (h2 t (interior_subset ht)).hasDerivWithinAt)
      fun t ht ↦ hsign t (interior_subset ht)
  have h := MathlibExt.Analysis.VanDerCorputDerivativeTests.norm_integral_exp_le_of_deriv_monotone
    hab (lam := 2 * Real.pi * lam) (by positivity) (φ := fun t ↦ 2 * Real.pi * u t)
    (φ' := fun t ↦ 2 * Real.pi * u' t) (fun t ht ↦ (h1 t ht).const_mul _)
    (continuousOn_const.mul hu'c)
    (Or.inl fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (hmono hx hy hxy) (by positivity))
    fun t ht ↦ by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      exact mul_le_mul_of_nonneg_left (hbd t ht) (by positivity)
  refine h.trans ?_
  rw [div_le_div_iff₀ (by positivity) hlam]
  nlinarith [Real.pi_gt_three]

/-- Second derivative test on the unit interval. -/
private theorem vdc_second {u u' u'' : ℝ → ℝ} {lam : ℝ} (hlam : 1 ≤ lam)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' t) t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u' (u'' t) t)
    (hc : ContinuousOn u'' (Icc 0 1)) (hbd : ∀ t ∈ Icc (0 : ℝ) 1, lam ≤ u'' t) :
    ‖∫ t in (0 : ℝ)..1, ee (u t)‖ ≤ 4 / Real.sqrt lam := by
  have hl0 : 0 < lam := by linarith
  have h := MathlibExt.Analysis.VanDerCorputDerivativeTests.norm_integral_exp_le_of_second_deriv
    zero_le_one (r := 2 * Real.pi * lam) (by positivity) (φ := fun t ↦ 2 * Real.pi * u t)
    (φ' := fun t ↦ 2 * Real.pi * u' t) (φ'' := fun t ↦ 2 * Real.pi * u'' t)
    (fun t ht ↦ (h1 t ht).const_mul _) (fun t ht ↦ (h2 t ht).const_mul _)
    (continuousOn_const.mul hc) fun t ht ↦
      (mul_le_mul_of_nonneg_left (hbd t ht) (by positivity)).trans (le_abs_self _)
  refine h.trans ?_
  have hs : 3 / 2 * Real.sqrt lam ≤ Real.sqrt (2 * Real.pi * lam) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hl0.le]
    nlinarith [Real.pi_gt_three]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end VanDerCorput

/-! ### The spherical cap as a graph -/

/-- The rescaled phase of a cap of the unit sphere of size `h`. -/
private def cφ (h : ℝ) (ξ : P) : ℝ := (1 - Real.sqrt (1 - h ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2))) / h ^ 2

/-- The gradient of the rescaled phase of a cap. -/
private def cG (h : ℝ) (ξ : P) : P := fun i ↦ ξ i / Real.sqrt (1 - h ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2))

/-- The surface kernel of a cap. -/
private def Kern (h : ℝ) (z : V) : ℂ := ∫ ξ in Q0, ee (dot z (Su (cφ h) ξ))

private theorem coord_sq_le {ξ : P} (hξ : ξ ∈ Q0) (i : Fin 2) : ξ i ^ 2 ≤ 1 := by
  have := hξ i
  nlinarith

/-- Derivatives of the profile `t ↦ (1 - √(1 - h² (t² + b²))) / h²` of the cap. -/
private theorem cap_deriv {h b t : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 100) (hb : b ^ 2 ≤ 1)
    (ht : t ^ 2 ≤ 1) :
    HasDerivAt (fun s ↦ (1 - Real.sqrt (1 - h ^ 2 * (s ^ 2 + b ^ 2))) / h ^ 2)
      (t / Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2))) t ∧
    HasDerivAt (fun s ↦ s / Real.sqrt (1 - h ^ 2 * (s ^ 2 + b ^ 2)))
      ((1 - h ^ 2 * b ^ 2) / Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2)) ^ 3) t := by
  have h2 : h ^ 2 ≤ 1 / 10000 := by nlinarith
  have hpos : 0 < 1 - h ^ 2 * (t ^ 2 + b ^ 2) := by nlinarith [sq_nonneg t, sq_nonneg b]
  set s := Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hpos
  have hss : s ^ 2 = 1 - h ^ 2 * (t ^ 2 + b ^ 2) := Real.sq_sqrt hpos.le
  have d0 : HasDerivAt (fun s : ℝ ↦ 1 - h ^ 2 * (s ^ 2 + b ^ 2)) (-(h ^ 2 * (2 * t))) t := by
    have := (((hasDerivAt_pow 2 t).add_const (b ^ 2)).const_mul (h ^ 2)).const_sub 1
    simpa using this
  have d1 : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - h ^ 2 * (s ^ 2 + b ^ 2)))
      (-(h ^ 2 * (2 * t)) / (2 * s)) t := d0.sqrt hpos.ne'
  constructor
  · refine ((d1.const_sub 1).div_const (h ^ 2)).congr_deriv ?_
    field_simp
  · refine ((hasDerivAt_id t).div d1 hs0.ne').congr_deriv ?_
    simp only [id, ← hs]
    have e : (1 - h ^ 2 * b ^ 2) = s ^ 2 + h ^ 2 * t ^ 2 := by rw [hss]; ring
    rw [e]
    field_simp
    ring

private theorem cap_second_bounds {h b t : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 100) (hb : b ^ 2 ≤ 1)
    (ht : t ^ 2 ≤ 1) :
    1 / 2 ≤ (1 - h ^ 2 * b ^ 2) / Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2)) ^ 3 ∧
      |t / Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2))| ≤ 2 := by
  have h2 : h ^ 2 ≤ 1 / 10000 := by nlinarith
  have hq : h ^ 2 * (t ^ 2 + b ^ 2) ≤ 2 / 10000 := by
    nlinarith [sq_nonneg t, sq_nonneg b, sq_nonneg h]
  have hq0 : 0 ≤ h ^ 2 * (t ^ 2 + b ^ 2) := by positivity
  have hpos : 0 < 1 - h ^ 2 * (t ^ 2 + b ^ 2) := by linarith
  set s := Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hpos
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hs2 : 1 / 2 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have h3 : s ^ 3 ≤ 1 := pow_le_one₀ hs0.le hs1
    nlinarith [sq_nonneg b, sq_nonneg h]
  · have : |t| ≤ 1 := by rwa [← sq_le_one_iff_abs_le_one]
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    linarith

private theorem norm_integral_ee_neg (A : ℝ → ℝ) :
    ‖∫ t in (0 : ℝ)..1, ee (-(A t))‖ = ‖∫ t in (0 : ℝ)..1, ee (A t)‖ := by
  have h : ∫ t in (0 : ℝ)..1, ee (-(A t)) = (starRingEnd ℂ) (∫ t in (0 : ℝ)..1, ee (A t)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← integral_conj]
    simp only [conj_ee]
  rw [h, RCLike.norm_conj]

/-- Decay of the one-dimensional sections of the kernel. -/
private theorem section_decay {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 100) {b : ℝ} (hb : b ^ 2 ≤ 1)
    (p q c : ℝ) {Z : ℝ} (hZ : 1 ≤ Z) (hpq : Z ≤ |p| ∨ Z ≤ |q|) :
    ‖∫ t in (0 : ℝ)..1, ee (p * t + c +
      q * ((1 - Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2))) / h ^ 2))‖ ≤ 16 / Real.sqrt Z := by
  have hZ0 : 0 < Z := by linarith
  have hsZ : 1 ≤ Real.sqrt Z := Real.one_le_sqrt.2 hZ
  have hsZ0 : 0 < Real.sqrt Z := by linarith
  have hsZZ : Real.sqrt Z * Real.sqrt Z = Z := Real.mul_self_sqrt hZ0.le
  -- the general form for a nonnegative coefficient of the profile
  have core : ∀ p q c : ℝ, 0 ≤ q → (Z ≤ |p| ∨ Z ≤ q) → ‖∫ t in (0 : ℝ)..1, ee (p * t + c +
      q * ((1 - Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2))) / h ^ 2))‖ ≤ 16 / Real.sqrt Z := by
    intro p q c hq hpq
    set u : ℝ → ℝ := fun t ↦ p * t + c +
      q * ((1 - Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2))) / h ^ 2) with hu
    set u' : ℝ → ℝ := fun t ↦ p + q * (t / Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2))) with hu'
    set u'' : ℝ → ℝ := fun t ↦ q * ((1 - h ^ 2 * b ^ 2) /
      Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2)) ^ 3) with hu''
    have tsq : ∀ t ∈ Icc (0 : ℝ) 1, t ^ 2 ≤ 1 := fun t ht ↦ by nlinarith [ht.1, ht.2]
    have d1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' t) t := fun t ht ↦ by
      have e1 := (cap_deriv hh hh1 hb (tsq t ht)).1.const_mul q
      have e2 : HasDerivAt (fun t ↦ p * t + c) p t := by
        simpa using ((hasDerivAt_id t).const_mul p).add_const c
      exact e2.add e1
    have d2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u' (u'' t) t := fun t ht ↦
      ((cap_deriv hh hh1 hb (tsq t ht)).2.const_mul q).const_add p
    have hc : ContinuousOn u'' (Icc 0 1) := by
      intro t ht
      have h2 : h ^ 2 ≤ 1 / 10000 := by nlinarith
      have hpos : 0 < 1 - h ^ 2 * (t ^ 2 + b ^ 2) := by
        nlinarith [sq_nonneg t, sq_nonneg b, tsq t ht]
      refine ContinuousAt.continuousWithinAt ?_
      have hne : Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2)) ^ 3 ≠ 0 :=
        pow_ne_zero _ (Real.sqrt_pos.2 hpos).ne'
      have hcs : Continuous fun t : ℝ ↦ Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2)) ^ 3 := by fun_prop
      exact continuousAt_const.mul (continuousAt_const.div hcs.continuousAt hne)
    have b1 : ∀ t ∈ Icc (0 : ℝ) 1, q / 2 ≤ u'' t := fun t ht ↦ by
      have := (cap_second_bounds hh hh1 hb (tsq t ht)).1
      simp only [hu'']
      nlinarith
    have b2 : ∀ t ∈ Icc (0 : ℝ) 1, |p| - 2 * q ≤ |u' t| := fun t ht ↦ by
      have h3 := (cap_second_bounds hh hh1 hb (tsq t ht)).2
      have h4 : |q * (t / Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2)))| ≤ 2 * q := by
        rw [abs_mul, abs_of_nonneg hq]
        nlinarith
      have h5 := abs_sub_abs_le_abs_sub p (-(q * (t / Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2)))))
      rw [abs_neg, sub_neg_eq_add] at h5
      simp only [hu']
      linarith
    by_cases hqZ : Z / 4 ≤ q
    · -- curvature
      by_cases hq2 : 1 ≤ q / 2
      · refine (vdc_second hq2 d1 d2 hc b1).trans ?_
        have h6 : Real.sqrt Z / 4 ≤ Real.sqrt (q / 2) := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [div_pow, sq, hsZZ]
          linarith
        rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by linarith)) hsZ0]
        linarith
      · push Not at hq2
        have h7 : Real.sqrt Z ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
        refine (norm_integral_ee_le zero_le_one).trans ?_
        rw [sub_zero, le_div_iff₀ hsZ0]
        linarith
    · -- no stationary point
      push Not at hqZ
      have hp : Z ≤ |p| := hpq.resolve_right (by linarith)
      refine (vdc_first zero_le_one (lam := Z / 2) (by linarith) d1 d2
        (fun t ht ↦ le_trans (by linarith) (b1 t ht))
        (fun t ht ↦ le_trans (by linarith) (b2 t ht))).trans ?_
      rw [div_le_div_iff₀ (by linarith) hsZ0]
      nlinarith
  rcases le_total 0 q with hq | hq
  · refine core p q c hq ?_
    rwa [abs_of_nonneg hq] at hpq
  · have h1 := core (-p) (-q) (-c) (by linarith) (by rwa [abs_neg, ← abs_of_nonpos hq])
    rw [← norm_integral_ee_neg]
    have e : ∀ t : ℝ, -(p * t + c + q * ((1 - Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2))) / h ^ 2)) =
        -p * t + -c + -q * ((1 - Real.sqrt (1 - h ^ 2 * (t ^ 2 + b ^ 2))) / h ^ 2) := fun t ↦ by
      ring
    simp only [e]
    exact h1

private theorem measurable_cφ (h : ℝ) : Measurable (cφ h) := by
  unfold cφ
  fun_prop

/-- Integrals over the unit square as iterated integrals, in either order. -/
private theorem integral_Q0 (F : P → ℂ) :
    ∫ ξ in Q0, F ξ = ∫ p in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, F ![p.1, p.2] := by
  have e := (volume_preserving_finTwoArrow ℝ).symm
  have h := e.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) F Q0
  rw [← h]
  have hs : (MeasurableEquiv.finTwoArrow (α := ℝ)).symm ⁻¹' Q0 =
      Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
    ext p
    simp only [mem_preimage, Q0, mem_ofPred_eq, Fin.forall_fin_two, mem_prod, mem_Ico]
    rfl
  rw [hs]
  rfl

/-- Decay of the surface kernel. -/
private theorem kern_decay {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 100) (z : V) {Z : ℝ} (hZ : 1 ≤ Z)
    (hz : ∃ i, Z ≤ |z i|) : ‖Kern h z‖ ≤ 16 / Real.sqrt Z := by
  set F : ℝ × ℝ → ℂ := fun p ↦ ee (dot z (Su (cφ h) ![p.1, p.2])) with hF
  have mv : Measurable fun p : ℝ × ℝ ↦ (![p.1, p.2] : P) := by fun_prop
  have mF : Measurable F :=
    (measurable_char (measurable_Su (measurable_cφ h)) z).comp mv
  have hK : Kern h z = ∫ p in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, F p := integral_Q0 _
  have hfin : volume (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hI : IntegrableOn F (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) :=
    Measure.integrableOn_of_bounded (M := 1) hfin mF.aestronglyMeasurable
      (ae_of_all _ fun p ↦ (norm_ee _).le)
  have hval : ∀ x y : ℝ, F (x, y) = ee (z 0 * x + z 1 * y +
      z 2 * ((1 - Real.sqrt (1 - h ^ 2 * (x ^ 2 + y ^ 2))) / h ^ 2)) := by
    intro x y
    simp [hF, dot, Su, cφ, Fin.sum_univ_three]
  have hB : (0 : ℝ) ≤ 16 / Real.sqrt Z := by positivity
  have outer : ∀ g : ℝ → ℂ, (∀ b ∈ Ico (0 : ℝ) 1, ‖g b‖ ≤ 16 / Real.sqrt Z) →
      ‖∫ b in Ico (0 : ℝ) 1, g b‖ ≤ 16 / Real.sqrt Z := by
    intro g hg
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ico (0 : ℝ) 1) (by simp) hg
    simpa using this
  have sq1 : ∀ b ∈ Ico (0 : ℝ) 1, b ^ 2 ≤ 1 := fun b hb ↦ by nlinarith [hb.1, hb.2]
  have conv : ∀ g : ℝ → ℂ, ∫ t in Ico (0 : ℝ) 1, g t = ∫ t in (0 : ℝ)..1, g t := fun g ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc]
  rw [hK]
  by_cases h1 : Z ≤ |z 1| ∨ Z ≤ |z 2|
  · rw [Measure.volume_eq_prod, setIntegral_prod _ hI]
    refine outer _ fun x hx ↦ ?_
    have e : ∀ y : ℝ, F (x, y) = ee (z 1 * y + z 0 * x +
        z 2 * ((1 - Real.sqrt (1 - h ^ 2 * (y ^ 2 + x ^ 2))) / h ^ 2)) := fun y ↦ by
      rw [hval, add_comm (x ^ 2), add_comm (z 0 * x)]
    rw [conv]
    simp only [e]
    exact section_decay hh hh1 (sq1 x hx) (z 1) (z 2) (z 0 * x) hZ h1
  · have h0 : Z ≤ |z 0| := by
      obtain ⟨i, hi⟩ := hz
      fin_cases i
      · exact hi
      · exact absurd (Or.inl hi) h1
      · exact absurd (Or.inr hi) h1
    have hsw : ∫ p in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, F p =
        ∫ y in Ico (0 : ℝ) 1, ∫ x in Ico (0 : ℝ) 1, F (x, y) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      refine integral_prod_symm _ ?_
      rw [Measure.prod_restrict]
      exact hI
    rw [hsw]
    refine outer _ fun y hy ↦ ?_
    rw [conv]
    simp only [hval]
    exact section_decay hh hh1 (sq1 y hy) (z 0) (z 2) (z 1 * y) hZ (Or.inl h0)

/-! ### Thickening the graph -/

/-- The one-dimensional thickening kernel. -/
private def k1 (R a s : ℝ) : ℝ := R * bβ (R * (s - a))

private theorem continuous_bβ : Continuous bβ := bump_spec.1

@[fun_prop]
private theorem measurable_bβ : Measurable bβ := continuous_bβ.measurable

private theorem k1_char {R : ℝ} (hR : 0 < R) (a x : ℝ) :
    ∫ s, (k1 R a s : ℂ) * ee (x * s) = ee (x * a) * bh (R⁻¹ * x) := by
  rw [← integral_add_right_eq_self _ a]
  have e : ∀ s, (k1 R a (s + a) : ℂ) * ee (x * (s + a)) =
      ee (x * a) * ((R : ℂ) * (fun u ↦ (bβ u : ℂ) * ee (R⁻¹ * x * u)) (R * s)) := by
    intro s
    have h1 : R⁻¹ * x * (R * s) = x * s := by field_simp
    simp only [k1, add_sub_cancel_right, h1, mul_add, ee_add]
    push_cast
    ring
  simp only [e]
  rw [integral_const_mul, integral_const_mul, Measure.integral_comp_mul_left
    (fun u ↦ (bβ u : ℂ) * ee (R⁻¹ * x * u)), ← bump_spec.2.2.2.2.1, abs_of_pos (inv_pos.2 hR),
    Complex.real_smul, ← mul_assoc (R : ℂ), ← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne',
    Complex.ofReal_one, one_mul]

private theorem k1_pair {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    ∫ s, ((k1 R a s * k1 R b s : ℝ) : ℂ) =
      (R : ℂ) * ∫ ζ, ((bβ ζ * bβ (ζ - R * (a - b)) : ℝ) : ℂ) := by
  rw [← integral_add_right_eq_self _ b]
  have e : ∀ s, ((k1 R a (s + b) * k1 R b (s + b) : ℝ) : ℂ) =
      (R : ℂ) * ((R : ℂ) * (fun ζ ↦ ((bβ ζ * bβ (ζ - R * (a - b)) : ℝ) : ℂ)) (R * s)) := by
    intro s
    have h1 : R * (s + b - a) = R * s - R * (a - b) := by ring
    simp only [k1, add_sub_cancel_right, h1]
    push_cast
    ring
  simp only [e]
  rw [integral_const_mul, integral_const_mul, Measure.integral_comp_mul_left
    (fun ζ ↦ ((bβ ζ * bβ (ζ - R * (a - b)) : ℝ) : ℂ)), abs_of_pos (inv_pos.2 hR),
    Complex.real_smul, ← mul_assoc (R : ℂ) ((R⁻¹ : ℝ) : ℂ), ← Complex.ofReal_mul,
    mul_inv_cancel₀ hR.ne', Complex.ofReal_one, one_mul]

/-- The sheared coordinates near a graph. -/
private def Th (φ : P → ℝ) (y : P × ℝ) : V := ![y.1 0, y.1 1, φ y.1 + y.2]

private theorem measurable_Th {φ : P → ℝ} (hφ : Measurable φ) : Measurable (Th φ) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  have h0 : Measurable fun y : P × ℝ ↦ y.1 0 := by fun_prop
  have h1 : Measurable fun y : P × ℝ ↦ y.1 1 := by fun_prop
  fin_cases i
  · exact h0
  · exact h1
  · exact (hφ.comp measurable_fst).add measurable_snd

private theorem shear_prod {φ : P → ℝ} (hφ : Measurable φ) {a : Fin 3 → ℝ → ℂ}
    (ha : ∀ i, Measurable (a i)) :
    ∫ y : P × ℝ, ∏ i, a i (Th φ y i) ∂(volume.prod volume) = ∏ i, ∫ s, a i s := by
  have hT : MeasurePreserving (fun y : P × ℝ ↦ (y.1, φ y.1 + y.2)) (volume.prod volume)
      (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure P)).skew_product (g := fun x t ↦ φ x + t)
      ((hφ.comp measurable_fst).add measurable_snd)
      (ae_of_all _ fun x ↦ map_add_left_eq_self volume (φ x))
  set F : P × ℝ → ℂ := fun q ↦ (a 0 (q.1 0) * a 1 (q.1 1)) * a 2 q.2 with hF
  have mF : Measurable F := by
    have := ha 0
    have := ha 1
    have := ha 2
    fun_prop
  have e : ∀ y : P × ℝ, ∏ i, a i (Th φ y i) = F (y.1, φ y.1 + y.2) := fun y ↦ by
    simp [hF, Th, Fin.prod_univ_three]
  simp only [e]
  rw [← integral_map hT.measurable.aemeasurable mF.aestronglyMeasurable, hT.map_eq,
    integral_prod_mul (fun p : P ↦ a 0 (p 0) * a 1 (p 1)) (a 2), Fin.prod_univ_three]
  congr 1
  have := integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ))
    (fun i t ↦ (![a 0, a 1] : Fin 2 → ℝ → ℂ) i t)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  exact this

/-- The thickening kernel. -/
private def kk (R : ℝ) (φ : P → ℝ) (ξ : P) (y : P × ℝ) : ℝ := ∏ i, k1 R (Su φ ξ i) (Th φ y i)

private theorem measurable_kk (R : ℝ) {φ : P → ℝ} (hφ : Measurable φ) :
    Measurable fun p : P × (P × ℝ) ↦ kk R φ p.1 p.2 := by
  have h1 : ∀ i, Measurable fun p : P × (P × ℝ) ↦ Su φ p.1 i := fun i ↦
    (measurable_pi_apply i).comp ((measurable_Su hφ).comp measurable_fst)
  have h2 : ∀ i, Measurable fun p : P × (P × ℝ) ↦ Th φ p.2 i := fun i ↦
    (measurable_pi_apply i).comp ((measurable_Th hφ).comp measurable_snd)
  unfold kk k1
  exact Finset.measurable_prod _ fun i _ ↦
    (measurable_bβ.comp (((h2 i).sub (h1 i)).const_mul R)).const_mul R

private theorem kk_char {R : ℝ} (hR : 0 < R) {φ : P → ℝ} (hφ : Measurable φ) (ξ : P) (x : V) :
    ∫ y, (kk R φ ξ y : ℂ) * ee (dot x (Th φ y)) ∂(volume.prod volume) =
      ee (dot x (Su φ ξ)) * ∏ i, bh (R⁻¹ * x i) := by
  have e : ∀ y, (kk R φ ξ y : ℂ) * ee (dot x (Th φ y)) =
      ∏ i, (fun i s ↦ (k1 R (Su φ ξ i) s : ℂ) * ee (x i * s)) i (Th φ y i) := by
    intro y
    simp only [kk, dot, Fin.prod_univ_three, Fin.sum_univ_three, ee_add]
    push_cast
    ring
  simp only [e]
  rw [shear_prod hφ (a := fun i s ↦ (k1 R (Su φ ξ i) s : ℂ) * ee (x i * s)) fun i ↦ by
    have := continuous_ee.measurable
    unfold k1
    fun_prop]
  simp only [k1_char hR, dot, Fin.prod_univ_three, Fin.sum_univ_three, ee_add]
  ring

private theorem kk_pair {R : ℝ} (hR : 0 < R) {φ : P → ℝ} (hφ : Measurable φ) (ξ η : P) :
    ∫ y, ((kk R φ ξ y * kk R φ η y : ℝ) : ℂ) ∂(volume.prod volume) =
      ∫ x, ((Hw (R⁻¹ • x) : ℝ) : ℂ) * ee (dot x (Su φ ξ - Su φ η)) := by
  have e : ∀ y, ((kk R φ ξ y * kk R φ η y : ℝ) : ℂ) =
      ∏ i, (fun i s ↦ ((k1 R (Su φ ξ i) s * k1 R (Su φ η i) s : ℝ) : ℂ)) i (Th φ y i) := by
    intro y
    simp only [kk, ← Finset.prod_mul_distrib]
    push_cast
    rfl
  simp only [e]
  rw [shear_prod hφ (a := fun i s ↦ ((k1 R (Su φ ξ i) s * k1 R (Su φ η i) s : ℝ) : ℂ)) fun i ↦ by
    unfold k1
    fun_prop, fourier_Hw hR]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [k1_pair hR, Pi.sub_apply]

/-- The middle part of the unit square. -/
private def Q1 : Set P := {ξ | ∀ i, 1 / 4 ≤ ξ i ∧ ξ i < 3 / 4}

private theorem Q1_subset : Q1 ⊆ Q0 := fun ξ h i ↦ ⟨by linarith [(h i).1], by linarith [(h i).2]⟩

private theorem k1_eq_zero {R a s : ℝ} (hR : 0 < R) (h : R⁻¹ ≤ 6 * |s - a|) : k1 R a s = 0 := by
  rw [k1, bump_spec.2.1, mul_zero]
  rw [abs_mul, abs_of_pos hR]
  have := mul_le_mul_of_nonneg_left h hR.le
  rw [mul_inv_cancel₀ hR.ne'] at this
  linarith

/-- The set of sheared coordinates within `2 / R` of the graph. -/
private def Sh (R : ℝ) : Set (P × ℝ) := Q0 ×ˢ Icc (-(2 * R⁻¹)) (2 * R⁻¹)

private theorem kk_support {R : ℝ} (hR : 1 ≤ R) {φ : P → ℝ} {G : P → P} (h : Phase φ G) {ξ : P}
    (hξ : ξ ∈ Q1) {y : P × ℝ} (hy : kk R φ ξ y ≠ 0) : y ∈ Sh R ∧ ‖ξ - y.1‖ ≤ 1 / 6 * R⁻¹ := by
  have hR0 : 0 < R := by linarith
  have hRi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hRi0 : 0 < R⁻¹ := inv_pos.2 hR0
  have hne : ∀ i, 6 * |Th φ y i - Su φ ξ i| < R⁻¹ := by
    intro i
    by_contra hcon
    push Not at hcon
    exact hy (Finset.prod_eq_zero (Finset.mem_univ i) (k1_eq_zero hR0 hcon))
  have c0 : 6 * |y.1 0 - ξ 0| < R⁻¹ := hne 0
  have c1 : 6 * |y.1 1 - ξ 1| < R⁻¹ := hne 1
  have c2 : 6 * |φ y.1 + y.2 - φ ξ| < R⁻¹ := hne 2
  have hn : ‖ξ - y.1‖ ≤ 1 / 6 * R⁻¹ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
      linarith
    · rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
      linarith
  have hyQ : y.1 ∈ Q0 := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have a := abs_lt.1 (show |y.1 0 - ξ 0| < 1 / 6 by linarith)
      constructor <;> linarith [(hξ 0).1, (hξ 0).2, a.1, a.2]
    · have a := abs_lt.1 (show |y.1 1 - ξ 1| < 1 / 6 by linarith)
      constructor <;> linarith [(hξ 1).1, (hξ 1).2, a.1, a.2]
  refine ⟨⟨hyQ, ?_⟩, hn⟩
  have s := h.sub_grad (Q1_subset hξ) hyQ hyQ
  rw [sub_self, norm_zero, mul_zero, zero_add] at s
  have n0 := norm_nonneg (ξ - y.1)
  have hp : |φ ξ - φ y.1| ≤ 6 * ‖ξ - y.1‖ := by
    have s' := abs_le.1 s
    have g0 : |G y.1 0 * (ξ 0 - y.1 0)| ≤ 2 * ‖ξ - y.1‖ := by
      rw [abs_mul]
      exact mul_le_mul (h.grad_le hyQ 0) (abs_coord_le (ξ - y.1) 0) (abs_nonneg _) zero_le_two
    have g1 : |G y.1 1 * (ξ 1 - y.1 1)| ≤ 2 * ‖ξ - y.1‖ := by
      rw [abs_mul]
      exact mul_le_mul (h.grad_le hyQ 1) (abs_coord_le (ξ - y.1) 1) (abs_nonneg _) zero_le_two
    have g0' := abs_le.1 g0
    have g1' := abs_le.1 g1
    have sq : 2 * ‖ξ - y.1‖ * ‖ξ - y.1‖ ≤ 2 * ‖ξ - y.1‖ := by nlinarith
    rw [abs_le]
    constructor <;> linarith
  have hp' := abs_le.1 (hp.trans (show 6 * ‖ξ - y.1‖ ≤ R⁻¹ by linarith))
  have c2' := abs_lt.1 (show |φ y.1 + y.2 - φ ξ| < R⁻¹ by linarith [abs_nonneg (φ y.1 + y.2 - φ ξ)])
  constructor <;> linarith

private theorem volume_Sh_lt (R : ℝ) : (volume.prod volume : Measure (P × ℝ)) (Sh R) < ⊤ := by
  rw [Sh, Measure.prod_prod, volume_Q0, one_mul, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private theorem kk_bound : ∃ B : ℝ, 0 < B ∧ ∀ (R : ℝ) (_ : 0 < R) (φ : P → ℝ) (ξ : P) (y : P × ℝ),
    |kk R φ ξ y| ≤ B * R ^ 3 := by
  obtain ⟨B, hB, hb⟩ := bump_spec.2.2.1
  refine ⟨B ^ 3, by positivity, fun R hR φ ξ y ↦ ?_⟩
  have h : ∀ i, |k1 R (Su φ ξ i) (Th φ y i)| ≤ B * R := fun i ↦ by
    rw [k1, abs_mul, abs_of_pos hR, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb _) hR.le
  rw [kk, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ h i).trans (le_of_eq ?_)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-! ### The extension operator on sparse families of balls, in `L²` -/

private theorem lintegral_Hw : ∃ C : ℝ≥0, ∀ (R : ℝ) (_ : 0 < R),
    ∫⁻ x : V, ENNReal.ofReal (Hw (R⁻¹ • x)) ≤ C * ENNReal.ofReal R ^ 3 := by
  obtain ⟨C, hC⟩ := Hw_neg_le
  refine ⟨C * Real.pi.toNNReal ^ 3, fun R hR ↦ ?_⟩
  calc _ ≤ ∫⁻ x : V, C * ww (R⁻¹ • x) :=
        lintegral_mono fun x ↦ (hC _).trans (mul_le_mul_right (ww_pow_le _ 4) _)
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_ww hR, ENNReal.ofReal_mul Real.pi_pos.le]
        push_cast
        change _ = (C : ℝ≥0∞) * ENNReal.ofReal Real.pi ^ 3 * _
        ring

/-- The trace estimate on one ball. -/
private theorem trace_estimate : ∃ C : ℝ≥0, ∀ (R : ℕ) (_ : 0 < R) (φ : P → ℝ) (_ : Measurable φ)
    (f : P → ℂ) (_ : Adm f) (y : V),
    ∫⁻ x, ‖Ext volume (Su φ) f x‖ₑ ^ 2 * ENNReal.ofReal (Hw ((R : ℝ)⁻¹ • (x - y))) ≤
      C * ENNReal.ofReal R * ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
  obtain ⟨C, hC⟩ := lintegral_Hw
  refine ⟨9 * C, fun R hR φ hφ f hf y ↦ ?_⟩
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hSu := measurable_Su hφ
  have horth := orth_sum_Hw_at (grid R) (nearc 1) 9 (fun i j ↦ nearc_symm i j)
    (fun i _ ↦ by simpa using card_nearc 1 (grid R) i) (μ := (volume : Measure P)) hSu
    (f := fun m ↦ pc R m f) (fun m ↦ (hf.pc R m).integrable) hR' (by
      intro i _ j _ hij ξ η h1 h2
      have hfar := far_of_not_near hR (ξ := ξ) (η := η) (by
        rwa [(pc_ne_zero h1).1, (pc_ne_zero h2).1])
      by_contra hcon
      push Not at hcon
      have : ‖ξ - η‖ < (R : ℝ)⁻¹ := by
        rw [pi_norm_lt_iff (by positivity)]
        exact Fin.forall_fin_two.2 ⟨hcon 0, hcon 1⟩
      linarith) y
  have hs : ∀ x, ∑ m ∈ grid R, Ext volume (Su φ) (pc R m f) x = Ext volume (Su φ) f x := by
    intro x
    rw [← Ext_sum _ _ hSu fun m _ ↦ (hf.pc R m).integrable]
    simp only [sum_pc hR hf.supp]
  simp only [hs] at horth
  refine horth.trans ?_
  have hp : ∀ m ∈ grid R, ∫⁻ x, ‖Ext volume (Su φ) (pc R m f) x‖ₑ ^ 2 *
      ENNReal.ofReal (Hw ((R : ℝ)⁻¹ • (x - y))) ≤
        C * ENNReal.ofReal R * ∫⁻ ξ, ‖pc R m f ξ‖ₑ ^ 2 := by
    intro m _
    calc _ ≤ ∫⁻ x, (∫⁻ ξ, ‖pc R m f ξ‖ₑ) ^ 2 * ENNReal.ofReal (Hw ((R : ℝ)⁻¹ • (x - y))) :=
          lintegral_mono fun x ↦ mul_le_mul_left (pow_le_pow_left' (enorm_Ext_le _ _ _ _) 2) _
      _ = (∫⁻ ξ, ‖pc R m f ξ‖ₑ) ^ 2 * ∫⁻ x : V, ENNReal.ofReal (Hw ((R : ℝ)⁻¹ • x)) := by
          rw [lintegral_const_mul' _ _ (by simpa using (hf.pc R m).lintegral_lt_top.ne),
            lintegral_shift _ y]
          simp only [add_sub_cancel_right]
      _ ≤ (ENNReal.ofReal (R : ℝ)⁻¹ ^ 2 * ∫⁻ ξ, ‖pc R m f ξ‖ₑ ^ 2) *
            (C * ENNReal.ofReal R ^ 3) := mul_le_mul' (sq_lintegral_pc_le hR m hf) (hC R hR')
      _ = C * ENNReal.ofReal R * (∫⁻ ξ, ‖pc R m f ξ‖ₑ ^ 2) *
            (ENNReal.ofReal (R : ℝ)⁻¹ * ENNReal.ofReal R) ^ 2 := by ring
      _ = _ := by rw [ofReal_inv_mul hR', one_pow, mul_one]
  refine (mul_le_mul_right (Finset.sum_le_sum hp) _).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, sum_lintegral_pc hR hf (G := fun z ↦ ‖z‖ₑ ^ 2) (by fun_prop) (by simp)]
  push_cast
  ring

/-- The dual operator. -/
private def Dual (φ : P → ℝ) (g : V → ℂ) (ξ : P) : ℂ := ∫ x, g x * ee (-dot x (Su φ ξ))

private theorem measurable_dual_char {φ : P → ℝ} (hφ : Measurable φ) :
    Measurable fun p : P × V ↦ ee (-dot p.2 (Su φ p.1)) :=
  continuous_ee.measurable.comp (continuous_dot.measurable.comp
    (measurable_snd.prodMk ((measurable_Su hφ).comp measurable_fst))).neg

private theorem measurable_Dual {φ : P → ℝ} (hφ : Measurable φ) {g : V → ℂ} (hg : Measurable g) :
    Measurable (Dual φ g) := by
  have hm := measurable_dual_char hφ
  exact (StronglyMeasurable.integral_prod_right' (f := fun p : P × V ↦
    g p.2 * ee (-dot p.2 (Su φ p.1)))
      ((hg.comp measurable_snd).mul hm).stronglyMeasurable).measurable

private theorem norm_Dual_le (φ : P → ℝ) (g : V → ℂ) (ξ : P) : ‖Dual φ g ξ‖ ≤ ∫ x, ‖g x‖ :=
  (norm_integral_le_integral_norm _).trans (by simp [norm_ee])

/-- Duality between the extension operator and the dual operator. -/
private theorem dual_pairing {φ : P → ℝ} (hφ : Measurable φ) {f : P → ℂ} (hf : Integrable f)
    {g : V → ℂ}
    (hg : Integrable g) : ∫ x, g x * (starRingEnd ℂ) (Ext volume (Su φ) f x) =
      ∫ ξ, (starRingEnd ℂ) (f ξ) * Dual φ g ξ := by
  have hf' : Integrable fun ξ ↦ (starRingEnd ℂ) (f ξ) :=
    (Complex.conjLIE.integrable_comp_iff).2 hf
  have hi : Integrable (fun p : P × V ↦ (starRingEnd ℂ) (f p.1) *
      (g p.2 * ee (-dot p.2 (Su φ p.1)))) (volume.prod volume) := by
    simp only [← mul_assoc]
    exact (hf'.mul_prod hg).mul_bdd (c := 1) (measurable_dual_char hφ).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (norm_ee _).le)
  have h1 : ∀ x, g x * (starRingEnd ℂ) (Ext volume (Su φ) f x) =
      ∫ ξ, (starRingEnd ℂ) (f ξ) * (g x * ee (-dot x (Su φ ξ))) := by
    intro x
    rw [Ext, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [map_mul, conj_ee]
    ring
  simp only [h1, Dual, ← integral_const_mul]
  exact (integral_integral_swap hi).symm

/-- The kernel of the composition of the dual operator with its adjoint on the unit square. -/
private theorem dual_kernel {φ : P → ℝ} (hφ : Measurable φ) {g k : V → ℂ} (hg : Integrable g)
    (hk : Integrable k) : ∫ ξ in Q0, Dual φ g ξ * (starRingEnd ℂ) (Dual φ k ξ) =
      ∫ p : V × V, g p.1 * (starRingEnd ℂ) (k p.2) *
        ∫ ξ in Q0, ee (dot (p.2 - p.1) (Su φ ξ)) := by
  have hk' : Integrable fun x ↦ (starRingEnd ℂ) (k x) :=
    (Complex.conjLIE.integrable_comp_iff).2 hk
  have hfin : IsFiniteMeasure (volume.restrict Q0) := ⟨by simp [volume_Q0]⟩
  have hm : Measurable fun q : P × (V × V) ↦ ee (dot (q.2.2 - q.2.1) (Su φ q.1)) :=
    continuous_ee.measurable.comp (continuous_dot.measurable.comp
      (((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_Su hφ).comp measurable_fst)))
  have hi : Integrable (fun q : P × (V × V) ↦ g q.2.1 * (starRingEnd ℂ) (k q.2.2) *
      ee (dot (q.2.2 - q.2.1) (Su φ q.1))) ((volume.restrict Q0).prod (volume.prod volume)) := by
    have h1 := (integrable_const (μ := volume.restrict Q0) (1 : ℂ)).mul_prod (hg.mul_prod hk')
    simp only [one_mul] at h1
    exact h1.mul_bdd (c := 1) hm.aestronglyMeasurable (ae_of_all _ fun _ ↦ (norm_ee _).le)
  have h1 : ∀ ξ, Dual φ g ξ * (starRingEnd ℂ) (Dual φ k ξ) =
      ∫ p : V × V, g p.1 * (starRingEnd ℂ) (k p.2) * ee (dot (p.2 - p.1) (Su φ ξ)) := by
    intro ξ
    rw [Dual, Dual, ← integral_conj, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have e : ee (dot (p.2 - p.1) (Su φ ξ)) = ee (-dot p.1 (Su φ ξ)) * ee (dot p.2 (Su φ ξ)) := by
      rw [← ee_add]
      congr 1
      simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      ring
    simp only [map_mul, conj_ee, neg_neg, e]
    ring
  simp only [h1]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  exact integral_const_mul _ _

/-- A bound for the surface kernel of a phase away from the origin. -/
private def Decay (φ : P → ℝ) : Prop := ∀ (z : V) (Z : ℝ), 1 ≤ Z → (∃ i, Z ≤ |z i|) →
  ‖∫ ξ in Q0, ee (dot z (Su φ ξ))‖ ≤ 16 / Real.sqrt Z

/-- The localised weight around `y`, cut off at distance `D`. -/
private def cw (R D : ℝ) (y x : V) : ℝ :=
  (Metric.closedBall y D).indicator (fun x ↦ Hw (R⁻¹ • (x - y))) x

private theorem cw_nonneg (R D : ℝ) (y x : V) : 0 ≤ cw R D y x :=
  indicator_nonneg (fun _ _ ↦ Hw_nonneg _) _

private theorem cw_le (R D : ℝ) (y x : V) : cw R D y x ≤ Hw (R⁻¹ • (x - y)) :=
  indicator_le_self' (fun _ _ ↦ Hw_nonneg _) _

private theorem measurable_cw (R D : ℝ) (y : V) : Measurable (cw R D y) :=
  Measurable.indicator (by fun_prop) Metric.isClosed_closedBall.measurableSet

private theorem integrable_Hw_sub {R : ℝ} (hR : 0 < R) (y : V) :
    Integrable fun x : V ↦ Hw (R⁻¹ • (x - y)) :=
  (integrable_Hw hR).comp_sub_right y

private theorem integrable_cw {R : ℝ} (hR : 0 < R) (D : ℝ) (y : V) : Integrable (cw R D y) :=
  (integrable_Hw_sub hR y).indicator Metric.isClosed_closedBall.measurableSet

/-- The density dual to the restriction of an extension to a ball. -/
private def gd (φ : P → ℝ) (f : P → ℂ) (R D : ℝ) (y x : V) : ℂ := Ext volume (Su φ)
    f x * (cw R D y x : ℂ)

private theorem norm_Ext_le_one {φ : P → ℝ} {f : P → ℂ} (hf : Adm f) (hf1 : ∀ ξ, ‖f ξ‖ ≤ 1) (x : V)
    :
    ‖Ext volume (Su φ) f x‖ ≤ 1 := by
  refine (norm_Ext_le _ _ _ _).trans ?_
  have h : ∀ ξ, ‖f ξ‖ ≤ Q0.indicator (fun _ ↦ (1 : ℝ)) ξ := by
    intro ξ
    by_cases h : ξ ∈ Q0
    · rw [indicator_of_mem h]
      exact hf1 ξ
    · rw [indicator_of_notMem h, hf.supp ξ h, norm_zero]
  have hi : Integrable (Q0.indicator fun _ ↦ (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Q0).2 (integrableOn_const (by simp [volume_Q0]))
  refine (integral_mono hf.integrable.norm hi h).trans ?_
  rw [integral_indicator measurableSet_Q0]
  simp [Measure.real, volume_Q0]

private theorem norm_gd_le {φ : P → ℝ} {f : P → ℂ} {R : ℝ} {D : ℝ} (hf : Adm f)
    (hf1 : ∀ ξ, ‖f ξ‖ ≤ 1) (y x : V) :
    ‖gd φ f R D y x‖ ≤ cw R D y x := by
  rw [gd, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cw_nonneg _ _ _ _)]
  exact mul_le_of_le_one_left (cw_nonneg _ _ _ _) (norm_Ext_le_one hf hf1 x)

private theorem measurable_gd {φ : P → ℝ} {f : P → ℂ} {R : ℝ} {D : ℝ} (hφ : Measurable φ)
    (hf : Adm f) (y : V) : Measurable (gd φ f R D y) :=
  (measurable_Ext_adm hφ hf).mul (Complex.measurable_ofReal.comp (measurable_cw R D y))

private theorem integrable_gd {φ : P → ℝ} {f : P → ℂ} {R : ℝ} {D : ℝ} (hφ : Measurable φ)
    (hf : Adm f) (hf1 : ∀ ξ, ‖f ξ‖ ≤ 1) (hR : 0 < R)
    (y : V) : Integrable (gd φ f R D y) :=
  (integrable_cw hR D y).mono' (measurable_gd hφ hf y).aestronglyMeasurable
    (ae_of_all _ fun x ↦ norm_gd_le hf hf1 y x)

/-- The local energy near `y`. -/
private def Sy (φ : P → ℝ) (f : P → ℂ) (R D : ℝ) (y : V) : ℝ :=
  ∫ x, ‖Ext volume (Su φ) f x‖ ^ 2 * cw R D y x

private theorem integrable_Sy {φ : P → ℝ} {f : P → ℂ} {R : ℝ} {D : ℝ} (hφ : Measurable φ)
    (hf : Adm f) (hf1 : ∀ ξ, ‖f ξ‖ ≤ 1) (hR : 0 < R)
    (y : V) : Integrable fun x ↦ ‖Ext volume (Su φ) f x‖ ^ 2 * cw R D y x := by
  have hm := measurable_Ext_adm hφ hf
  refine (integrable_cw hR D y).bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (norm_nonneg _) (norm_Ext_le_one hf hf1 x)

private theorem Sy_nonneg {φ : P → ℝ} {f : P → ℂ} {R : ℝ} {D : ℝ} (y : V) : 0 ≤ Sy φ f R D y :=
  integral_nonneg fun x ↦ mul_nonneg (by positivity) (cw_nonneg _ _ _ _)

/-- The local energy as a pairing. -/
private theorem Sy_pairing {φ : P → ℝ} {f : P → ℂ} {R : ℝ} {D : ℝ} (hφ : Measurable φ) (hf : Adm f)
    (hf1 : ∀ ξ, ‖f ξ‖ ≤ 1) (hR : 0 < R)
    (y : V) : ((Sy φ f R D y : ℝ) : ℂ) =
      ∫ ξ, (starRingEnd ℂ) (f ξ) * Dual φ (gd φ f R D y) ξ := by
  rw [← dual_pairing hφ hf.integrable (integrable_gd hφ hf hf1 hR y), Sy, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [gd]
  push_cast
  rw [← Complex.mul_conj']
  ring

private theorem adm_dual {φ : P → ℝ} {f : P → ℂ} {R : ℝ} {D : ℝ} (hφ : Measurable φ) (hf : Adm f)
    (y : V) :
    Adm (Q0.indicator (Dual φ (gd φ f R D y))) := by
  refine ⟨(measurable_Dual hφ (measurable_gd hφ hf y)).indicator measurableSet_Q0,
    ⟨∫ x, ‖gd φ f R D y x‖, fun ξ ↦ ?_⟩, fun ξ h ↦ indicator_of_notMem h _⟩
  exact (norm_indicator_le_norm_self _ _).trans (norm_Dual_le _ _ _)

private theorem integrable_sq_adm {k : P → ℂ} (hk : Adm k) : Integrable fun ξ ↦ ‖k ξ‖ ^ 2 := by
  obtain ⟨B, hB⟩ := hk.bdd
  have : ∀ ξ, ‖k ξ‖ ^ 2 = ‖k ξ‖ * ‖k ξ‖ := fun ξ ↦ sq _
  simp only [this]
  exact hk.integrable.norm.bdd_mul (c := B) hk.meas.norm.aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ by simpa using hB ξ)

/-- The diagonal terms. -/
private theorem diag_bound : ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (_ : 0 < R) (D : ℝ) (φ : P → ℝ)
    (_ : Measurable φ) (f : P → ℂ) (_ : Adm f) (_ : ∀ ξ, ‖f ξ‖ ≤ 1) (y : V),
    ∫ ξ in Q0, ‖Dual φ (gd φ f R D y) ξ‖ ^ 2 ≤ C * R * Sy φ f R D y := by
  obtain ⟨C, hC⟩ := trace_estimate
  refine ⟨C + 1, by positivity, fun R hR D φ hφ f hf hf1 y ↦ ?_⟩
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  set g := gd φ f R D y with hg
  have hgi := integrable_gd (D := D) hφ hf hf1 hR' y
  set k : P → ℂ := Q0.indicator (Dual φ g) with hk
  have hkA : Adm k := adm_dual hφ hf y
  set A : ℝ := ∫ ξ, ‖k ξ‖ ^ 2 with hA
  have hA0 : 0 ≤ A := integral_nonneg fun ξ ↦ by positivity
  have hAeq : ∫ ξ in Q0, ‖Dual φ g ξ‖ ^ 2 = A := by
    rw [hA, ← integral_indicator measurableSet_Q0]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    by_cases h : ξ ∈ Q0
    · simp [hk, h]
    · simp [hk, h]
  have mk := measurable_Ext_adm hφ hkA
  have mf := measurable_Ext_adm hφ hf
  have mc := measurable_cw (R : ℝ) D y
  -- the trace bound for `k`
  have hEk : ∀ x, ‖Ext volume (Su φ) k x‖ ≤ ∫ ξ, ‖k ξ‖ := norm_Ext_le _ _ _
  have ik : Integrable fun x ↦ ‖Ext volume (Su φ) k x‖ ^ 2 * cw R D y x := by
    refine (integrable_cw hR' D y).bdd_mul (c := (∫ ξ, ‖k ξ‖) ^ 2) (by fun_prop)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hEk x) 2
  have htr : ∫ x, ‖Ext volume (Su φ) k x‖ ^ 2 * cw R D y x ≤ C * R * A := by
    have h1 := hC R hR φ hφ k hkA y
    have h2 : ENNReal.ofReal (∫ x, ‖Ext volume (Su φ) k x‖ ^ 2 * cw R D y x) ≤
        ENNReal.ofReal (C * R * A) := by
      rw [ofReal_integral_eq_lintegral_ofReal ik (ae_of_all _ fun x ↦
        mul_nonneg (by positivity) (cw_nonneg _ _ _ _)), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, hA,
        ofReal_integral_eq_lintegral_ofReal (integrable_sq_adm hkA)
          (ae_of_all _ fun ξ ↦ by positivity)]
      refine le_trans (lintegral_mono fun x ↦ ?_) (h1.trans (le_of_eq ?_))
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (cw_le _ _ _ _)) _
      · congr 1
        refine lintegral_congr fun ξ ↦ ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  -- the pairing
  have hpair : (A : ℂ) = ∫ x, g x * (starRingEnd ℂ) (Ext volume (Su φ) k x) := by
    rw [dual_pairing hφ hkA.integrable hgi, hA, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    by_cases h : ξ ∈ Q0
    · simp only [hk, indicator_of_mem h]
      push_cast
      rw [← Complex.conj_mul']
    · simp [hk, h]
  have hAle : A ≤ ∫ x, ‖Ext volume (Su φ) f x‖ * ‖Ext volume (Su φ) k x‖ * cw R D y x := by
    have h1 : A = ‖(A : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hA0]
    rw [h1, hpair]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [hg, gd, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (cw_nonneg _ _ _ _)]
    ring
  set S := Sy φ f R D y with hS
  have iS := integrable_Sy (D := D) hφ hf hf1 hR' y
  -- a quadratic inequality replaces the Cauchy--Schwarz inequality
  set c : ℝ := (C + 1) * R with hc
  have hc0 : 0 < c := by positivity
  have hq : ∫ x, ‖Ext volume (Su φ) f x‖ * ‖Ext volume (Su φ) k x‖ * cw R D y x ≤
      c / 2 * S + 1 / (2 * c) * (C * R * A) := by
    have i3 : Integrable fun x ↦ c / 2 * (‖Ext volume (Su φ) f x‖ ^ 2 * cw R D y x) +
        1 / (2 * c) * (‖Ext volume (Su φ) k x‖ ^ 2 * cw R D y x) :=
      (iS.const_mul _).add (ik.const_mul _)
    refine (integral_mono_of_nonneg (ae_of_all _ fun x ↦ mul_nonneg (by positivity)
      (cw_nonneg _ _ _ _)) i3 (ae_of_all _ fun x ↦ ?_)).trans ?_
    · set a := ‖Ext volume (Su φ) f x‖
      set b := ‖Ext volume (Su φ) k x‖
      have h1 : a * b ≤ c / 2 * a ^ 2 + 1 / (2 * c) * b ^ 2 := by
        have : 0 ≤ 1 / (2 * c) * (c * a - b) ^ 2 := by positivity
        have e : 1 / (2 * c) * (c * a - b) ^ 2 = c / 2 * a ^ 2 + 1 / (2 * c) * b ^ 2 - a * b := by
          field_simp
          ring
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (cw_nonneg (R : ℝ) D y x)
      simp only
      linarith
    · rw [integral_add (iS.const_mul _) (ik.const_mul _), integral_const_mul, integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htr (by positivity))
  have hhalf : 1 / (2 * c) * (C * R * A) ≤ A / 2 := by
    rw [hc, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hR'.le hA0]
  rw [hAeq]
  linarith

/-- The off-diagonal terms. -/
private theorem offdiag_bound {φ : P → ℝ} {f : P → ℂ} {R : ℝ} {D : ℝ} (hφ : Measurable φ)
    (hdec : Decay φ) (hf : Adm f) (hf1 : ∀ ξ, ‖f ξ‖ ≤ 1)
    (hR : 0 < R) (hD : 2 ≤ D) {y z : V} (hyz : D ≤ ‖y - z‖) :
    ‖∫ ξ in Q0, Dual φ (gd φ f R (D / 4) y) ξ *
        (starRingEnd ℂ) (Dual φ (gd φ f R (D / 4) z) ξ)‖ ≤
      16 / Real.sqrt (D / 2) * (∫ x : V, Hw (R⁻¹ • x)) ^ 2 := by
  rw [dual_kernel hφ (integrable_gd hφ hf hf1 hR y) (integrable_gd hφ hf hf1 hR z)]
  have hD0 : 0 ≤ 16 / Real.sqrt (D / 2) := by positivity
  have hdom : Integrable (fun p : V × V ↦ 16 / Real.sqrt (D / 2) *
      (cw R (D / 4) y p.1 * cw R (D / 4) z p.2)) (volume.prod volume) :=
    ((integrable_cw hR _ y).mul_prod (integrable_cw hR _ z)).const_mul _
  refine (norm_integral_le_of_norm_le hdom (ae_of_all _ fun p ↦ ?_)).trans ?_
  · by_cases h : p.1 ∈ Metric.closedBall y (D / 4) ∧ p.2 ∈ Metric.closedBall z (D / 4)
    · have hdist : D / 2 ≤ ‖p.2 - p.1‖ := by
        have h1 := h.1
        have h2 := h.2
        rw [mem_closedBall_iff_norm] at h1 h2
        have e : y - z = (p.2 - z) - (p.1 - y) - (p.2 - p.1) := by abel
        have h3 := norm_sub_le ((p.2 - z) - (p.1 - y)) (p.2 - p.1)
        have h4 := norm_sub_le (p.2 - z) (p.1 - y)
        rw [← e] at h3
        linarith
      have hex : ∃ i, D / 2 ≤ |(p.2 - p.1) i| := by
        by_contra hcon
        push Not at hcon
        have : ‖p.2 - p.1‖ < D / 2 := (pi_norm_lt_iff (by linarith)).2 hcon
        linarith
      have hk := hdec (p.2 - p.1) (D / 2) (by linarith) hex
      rw [norm_mul, norm_mul, RCLike.norm_conj, mul_comm]
      exact mul_le_mul hk (mul_le_mul (norm_gd_le hf hf1 _ _) (norm_gd_le hf hf1 _ _)
        (norm_nonneg _) (cw_nonneg _ _ _ _)) (by positivity) hD0
    · have h0 : gd φ f R (D / 4) y p.1 * (starRingEnd ℂ) (gd φ f R (D / 4) z p.2) = 0 := by
        rw [not_and_or] at h
        rcases h with h | h
        · simp [gd, cw, h]
        · simp [gd, cw, h]
      rw [h0, zero_mul, norm_zero]
      exact mul_nonneg hD0 (mul_nonneg (cw_nonneg _ _ _ _) (cw_nonneg _ _ _ _))
  · rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hD0
    rw [integral_prod_mul (fun x ↦ cw R (D / 4) y x) (fun x ↦ cw R (D / 4) z x), sq]
    have hI : ∀ y, ∫ x, cw R (D / 4) y x ≤ ∫ x : V, Hw (R⁻¹ • x) := fun y ↦ by
      refine (integral_mono (integrable_cw hR _ y) (integrable_Hw_sub hR y)
        fun x ↦ cw_le _ _ _ _).trans (le_of_eq ?_)
      exact integral_sub_right_eq_self (fun x : V ↦ Hw (R⁻¹ • x)) y
    exact mul_le_mul (hI y) (hI z) (integral_nonneg fun _ ↦ cw_nonneg _ _ _ _)
      (integral_nonneg fun _ ↦ Hw_nonneg _)

/-- The tail of the band-limited weight. -/
private theorem tail_Hw : ∃ C : ℝ≥0, ∀ (R D : ℝ) (_ : 0 < R) (_ : 0 < D) (y : V),
    ∫⁻ x in (Metric.closedBall y (D / 4))ᶜ, ENNReal.ofReal (Hw (R⁻¹ • (x - y))) ≤
      C * ENNReal.ofReal (R ^ 5 / D ^ 2) := by
  obtain ⟨C, hC⟩ := Hw_neg_le
  refine ⟨C * 16 * Real.pi.toNNReal ^ 3, fun R D hR hD y ↦ ?_⟩
  have hS : MeasurableSet (Metric.closedBall y (D / 4))ᶜ :=
    Metric.isClosed_closedBall.measurableSet.compl
  have hpt : ∀ x ∈ (Metric.closedBall y (D / 4))ᶜ, ENNReal.ofReal (Hw (R⁻¹ • (x - y))) ≤
      C * ENNReal.ofReal (16 * R ^ 2 / D ^ 2) * ww (R⁻¹ • (x - y)) := by
    intro x hx
    rw [mem_compl_iff, mem_closedBall_iff_norm, not_le] at hx
    obtain ⟨i, hi⟩ : ∃ i, D / 4 < |(x - y) i| := by
      by_contra hcon
      push Not at hcon
      exact absurd ((pi_norm_le_iff_of_nonneg (by positivity)).2 hcon) (not_le.2 hx)
    have h1 : ww (R⁻¹ • (x - y)) ≤ ENNReal.ofReal (16 * R ^ 2 / D ^ 2) := by
      calc ww (R⁻¹ • (x - y)) ≤ om ((R⁻¹ • (x - y)) i) := by
            rw [ww, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            exact mul_le_of_le_one_right' (Finset.prod_le_one fun _ _ ↦ om_le_one _)
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Pi.smul_apply, smul_eq_mul, mul_pow, div_le_div_iff₀ (by positivity)
              (by positivity)]
            have h2 : (D / 4) ^ 2 ≤ (x - y) i ^ 2 := by
              rw [← sq_abs ((x - y) i)]
              exact pow_le_pow_left₀ (by positivity) hi.le 2
            have h3 : 16 * R ^ 2 * (R⁻¹ ^ 2 * (x - y) i ^ 2) = 16 * (x - y) i ^ 2 := by
              field_simp
            nlinarith [sq_nonneg R]
    calc _ ≤ C * ww (R⁻¹ • (x - y)) ^ 5 := hC _
      _ = C * (ww (R⁻¹ • (x - y)) * ww (R⁻¹ • (x - y)) ^ 4) := by ring
      _ ≤ C * (ENNReal.ofReal (16 * R ^ 2 / D ^ 2) * ww (R⁻¹ • (x - y))) := by
          gcongr
          exact ww_pow_le _ 3
      _ = _ := by ring
  refine (setLIntegral_mono' hS hpt).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_const_mul _ (by fun_prop), lintegral_shift _ y]
  simp only [add_sub_cancel_right]
  rw [lintegral_ww hR]
  refine le_of_eq ?_
  have e : R ^ 5 / D ^ 2 = R ^ 2 / D ^ 2 * R ^ 3 := by ring
  rw [e, mul_div_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul Real.pi_pos.le,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hR.le, ENNReal.ofReal_ofNat]
  push_cast
  change _ = (C : ℝ≥0∞) * 16 * ENNReal.ofReal Real.pi ^ 3 * _
  ring

/-- The total energy on a sparse family of truncated balls. -/
private theorem sparse_trunc : ∃ C : ℝ, 0 < C ∧ ∀ (R N : ℕ) (_ : 0 < R) (_ : 0 < N) (φ : P → ℝ)
    (_ : Measurable φ) (_ : Decay φ) (f : P → ℂ) (_ : Adm f) (_ : ∀ ξ, ‖f ξ‖ ≤ 1) (Y : Finset V)
    (_ : Y.card ≤ N) (D : ℝ) (_ : 2 * (N : ℝ) ^ 4 * (R : ℝ) ^ 12 ≤ D)
    (_ : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → D ≤ ‖y - z‖),
    ∑ y ∈ Y, Sy φ f R (D / 4) y ≤ C * R := by
  obtain ⟨c, hc, hdiag⟩ := diag_bound
  obtain ⟨C, hC⟩ := lintegral_Hw
  refine ⟨2 * c + 16 * C ^ 2 / c, by positivity,
    fun R N hR hN φ hφ hdec f hf hf1 Y hY D hD hsep ↦ ?_⟩
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hD2 : 2 ≤ D := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
    have h2 : (1 : ℝ) ≤ (R : ℝ) ^ 12 := one_le_pow₀ hR1
    nlinarith [mul_le_mul h1 h2 zero_le_one (by positivity)]
  set H : V → P → ℂ := fun y ↦ Dual φ (gd φ f R (D / 4) y) with hH
  have mH : ∀ y, Measurable (H y) := fun y ↦ measurable_Dual hφ (measurable_gd hφ hf y)
  have hHb : ∀ y ξ, ‖H y ξ‖ ≤ ∫ x, ‖gd φ f R (D / 4) y x‖ := fun y ξ ↦ norm_Dual_le _ _ _
  have hfin : IsFiniteMeasure (volume.restrict Q0) := ⟨by simp [volume_Q0]⟩
  have iHH : ∀ y z, Integrable (fun ξ ↦ H y ξ * (starRingEnd ℂ) (H z ξ)) (volume.restrict Q0) := by
    intro y z
    refine Integrable.of_bound ((mH y).mul
      (Complex.continuous_conj.measurable.comp (mH z))).aestronglyMeasurable
      ((∫ x, ‖gd φ f R (D / 4) y x‖) * ∫ x, ‖gd φ f R (D / 4) z x‖) (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hHb y ξ) (hHb z ξ) (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
  set T := ∑ y ∈ Y, Sy φ f R (D / 4) y with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun y _ ↦ Sy_nonneg y
  set G : P → ℂ := fun ξ ↦ ∑ y ∈ Y, H y ξ with hG
  have mG : Measurable G := by fun_prop
  set I2 := ∫ ξ in Q0, ‖G ξ‖ ^ 2 with hI2
  have eG : ∀ ξ, ((‖G ξ‖ ^ 2 : ℝ) : ℂ) = ∑ y ∈ Y, ∑ z ∈ Y, H y ξ * (starRingEnd ℂ) (H z ξ) := by
    intro ξ
    push_cast
    rw [← Complex.mul_conj', hG, map_sum, Finset.sum_mul_sum]
  -- the mass of the weight
  set w := ∫ x : V, Hw ((R : ℝ)⁻¹ • x) with hw
  have hw0 : 0 ≤ w := integral_nonneg fun _ ↦ Hw_nonneg _
  have hw1 : w ≤ C * R ^ 3 := by
    have h1 := hC R hR'
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_Hw hR') (ae_of_all _ fun _ ↦ Hw_nonneg _),
      ← ENNReal.ofReal_pow hR'.le, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hoff : 16 / Real.sqrt (D / 2) * w ^ 2 ≤ 16 * C ^ 2 / N ^ 2 := by
    have h1 : (N : ℝ) ^ 2 * (R : ℝ) ^ 6 ≤ Real.sqrt (D / 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      calc _ = (N : ℝ) ^ 4 * (R : ℝ) ^ 12 := by ring
        _ ≤ D / 2 := by linarith
    have h2 : 0 < (N : ℝ) ^ 2 * (R : ℝ) ^ 6 := by positivity
    calc _ ≤ 16 / ((N : ℝ) ^ 2 * (R : ℝ) ^ 6) * (C * R ^ 3) ^ 2 := by gcongr
      _ = _ := by field_simp
  have hI2le : I2 ≤ c * R * T + 16 * C ^ 2 := by
    have e1 : (I2 : ℂ) = ∑ y ∈ Y, ∑ z ∈ Y, ∫ ξ in Q0, H y ξ * (starRingEnd ℂ) (H z ξ) := by
      rw [hI2, ← integral_complex_ofReal]
      simp only [eG]
      rw [integral_finsetSum _ fun y _ ↦ integrable_finsetSum _ fun z _ ↦ iHH y z]
      exact Finset.sum_congr rfl fun y _ ↦ integral_finsetSum _ fun z _ ↦ iHH y z
    have h0 : 0 ≤ I2 := integral_nonneg fun ξ ↦ by positivity
    have e2 : I2 = ‖(I2 : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg h0]
    have hterm : ∀ y ∈ Y, ∀ z ∈ Y, ‖∫ ξ in Q0, H y ξ * (starRingEnd ℂ) (H z ξ)‖ ≤
        (if y = z then c * R * Sy φ f R (D / 4) y else 0) + 16 * C ^ 2 / N ^ 2 := by
      intro y hy z hz
      by_cases h : y = z
      · subst h
        rw [ite_eq_left rfl]
        have e3 : ∫ ξ in Q0, H y ξ * (starRingEnd ℂ) (H y ξ) =
            ((∫ ξ in Q0, ‖H y ξ‖ ^ 2 : ℝ) : ℂ) := by
          rw [← integral_complex_ofReal]
          refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
          push_cast
          rw [← Complex.mul_conj']
        rw [e3, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun ξ ↦ by positivity)]
        have := hdiag R hR (D / 4) φ hφ f hf hf1 y
        have : 0 ≤ 16 * (C : ℝ) ^ 2 / N ^ 2 := by positivity
        linarith
      · rw [ite_eq_right h, zero_add]
        exact (offdiag_bound hφ hdec hf hf1 hR' hD2 (hsep y hy z hz h)).trans hoff
    rw [e2, e1]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y hy ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun z hz ↦ hterm y hy z hz)).trans ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [hT, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y hy ↦ by rw [Finset.sum_ite_eq, ite_eq_left hy]
    · have hcard : (Y.card : ℝ) ≤ N := by exact_mod_cast hY
      have h7 : 0 ≤ 16 * (C : ℝ) ^ 2 / (N : ℝ) ^ 2 := by positivity
      calc (Y.card : ℝ) * ((Y.card : ℝ) * (16 * (C : ℝ) ^ 2 / (N : ℝ) ^ 2)) ≤
            (N : ℝ) * ((N : ℝ) * (16 * (C : ℝ) ^ 2 / (N : ℝ) ^ 2)) :=
            mul_le_mul hcard (mul_le_mul_of_nonneg_right hcard h7) (by positivity) (by positivity)
        _ = 16 * (C : ℝ) ^ 2 := by field_simp
  -- the pairing with `f`
  have iG : Integrable (fun ξ ↦ ‖G ξ‖ ^ 2) (volume.restrict Q0) := by
    have h1 : Integrable (fun ξ ↦ ((‖G ξ‖ ^ 2 : ℝ) : ℂ)) (volume.restrict Q0) := by
      simp only [eG]
      exact integrable_finsetSum _ fun y _ ↦ integrable_finsetSum _ fun z _ ↦ iHH y z
    refine h1.norm.congr (ae_of_all _ fun ξ ↦ ?_)
    simp only
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have iH : ∀ y, Integrable fun ξ ↦ (starRingEnd ℂ) (f ξ) * H y ξ := by
    intro y
    refine ((Complex.conjLIE.integrable_comp_iff).2 hf.integrable).mul_bdd
      (c := ∫ x, ‖gd φ f R (D / 4) y x‖) (mH y).aestronglyMeasurable (ae_of_all _ (hHb y))
  have hTpair : (T : ℂ) = ∫ ξ in Q0, (starRingEnd ℂ) (f ξ) * G ξ := by
    have h1 : (T : ℂ) = ∫ ξ, (starRingEnd ℂ) (f ξ) * G ξ := by
      rw [hT]
      push_cast
      simp only [hG, Finset.mul_sum]
      rw [integral_finsetSum _ fun y _ ↦ iH y]
      exact Finset.sum_congr rfl fun y _ ↦ Sy_pairing hφ hf hf1 hR' y
    rw [h1, ← integral_indicator measurableSet_Q0]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    by_cases h : ξ ∈ Q0
    · simp [h]
    · simp [h, hf.supp ξ h]
  set lam := c * R with hlam
  have hlam0 : 0 < lam := by positivity
  have hTle : T ≤ lam / 2 + 1 / (2 * lam) * I2 := by
    have h1 : T = ‖(T : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hT0]
    rw [h1, hTpair]
    have i2 : Integrable (fun ξ ↦ lam / 2 + 1 / (2 * lam) * ‖G ξ‖ ^ 2) (volume.restrict Q0) :=
      (integrable_const _).add (iG.const_mul _)
    refine (norm_integral_le_of_norm_le i2 (ae_of_all _ fun ξ ↦ ?_)).trans (le_of_eq ?_)
    · rw [norm_mul, RCLike.norm_conj]
      have h2 : ‖f ξ‖ * ‖G ξ‖ ≤ ‖G ξ‖ := mul_le_of_le_one_left (norm_nonneg _) (hf1 ξ)
      have h3 : 0 ≤ 1 / (2 * lam) * (lam - ‖G ξ‖) ^ 2 := by positivity
      have e : 1 / (2 * lam) * (lam - ‖G ξ‖) ^ 2 =
          lam / 2 + 1 / (2 * lam) * ‖G ξ‖ ^ 2 - ‖G ξ‖ := by
        field_simp
        ring
      linarith
    · have h8 : ∫ _ in Q0, lam / 2 = lam / 2 := by simp [Measure.real, volume_Q0]
      rw [integral_add (integrable_const _) (iG.const_mul _), integral_const_mul, h8]
  have h1 : 1 / (2 * lam) * I2 ≤ 1 / (2 * lam) * (lam * T + 16 * C ^ 2) := by gcongr
  have h2 : 1 / (2 * lam) * (lam * T + 16 * C ^ 2) = T / 2 + 8 * C ^ 2 / lam := by
    field_simp
    ring
  have h3 : 8 * (C : ℝ) ^ 2 / lam ≤ 8 * C ^ 2 / c := by
    refine div_le_div_of_nonneg_left (by positivity) hc ?_
    rw [hlam]
    exact le_mul_of_one_le_right hc.le hR1
  have h4 : 16 * (C : ℝ) ^ 2 / c ≤ 16 * C ^ 2 / c * R := le_mul_of_one_le_right (by positivity) hR1
  have h5 : 16 * (C : ℝ) ^ 2 / c = 2 * (8 * C ^ 2 / c) := by ring
  have h6 : (2 * c + 16 * (C : ℝ) ^ 2 / c) * R = 2 * lam + 16 * C ^ 2 / c * R := by
    rw [hlam]
    ring
  rw [h6]
  linarith

/-- The total weighted energy on a sparse family of balls. -/
private theorem sparse_sq : ∃ C : ℝ≥0, ∀ (R N : ℕ) (_ : 0 < R) (_ : 0 < N) (φ : P → ℝ)
    (_ : Measurable φ) (_ : Decay φ) (f : P → ℂ) (_ : Adm f) (_ : ∀ ξ, ‖f ξ‖ ≤ 1) (Y : Finset V)
    (_ : Y.card ≤ N) (D : ℝ) (_ : 2 * (N : ℝ) ^ 4 * (R : ℝ) ^ 12 ≤ D)
    (_ : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → D ≤ ‖y - z‖),
    ∑ y ∈ Y, ∫⁻ x, ‖Ext volume (Su φ) f x‖ₑ ^ 2 * ENNReal.ofReal (Hw ((R : ℝ)⁻¹ • (x - y))) ≤
      C * R := by
  obtain ⟨C1, hC1, h1⟩ := sparse_trunc
  obtain ⟨C2, h2⟩ := tail_Hw
  refine ⟨C1.toNNReal + C2, fun R N hR hN φ hφ hdec f hf hf1 Y hY D hD hsep ↦ ?_⟩
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN4 : (N : ℝ) ≤ (N : ℝ) ^ 4 := le_self_pow₀ hN1 (by norm_num)
  have hR12 : (1 : ℝ) ≤ (R : ℝ) ^ 12 := one_le_pow₀ hR1
  have hDN : (N : ℝ) * (R : ℝ) ^ 12 ≤ D := by
    nlinarith [mul_le_mul_of_nonneg_right hN4 (by positivity : (0 : ℝ) ≤ (R : ℝ) ^ 12),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (by positivity : (0 : ℝ) ≤ (R : ℝ) ^ 12)]
  have hD1 : 1 ≤ D := le_trans (one_le_mul_of_one_le_of_one_le hN1 hR12) hDN
  have hD0 : 0 < D := by linarith
  have hsplit : ∀ y, ∫⁻ x, ‖Ext volume (Su φ) f x‖ₑ ^ 2 *
      ENNReal.ofReal (Hw ((R : ℝ)⁻¹ • (x - y))) ≤
        ENNReal.ofReal (Sy φ f R (D / 4) y) + C2 * ENNReal.ofReal ((R : ℝ) ^ 5 / D ^ 2) := by
    intro y
    rw [← lintegral_add_compl _ (Metric.isClosed_closedBall (x := y)
      (ε := D / 4)).measurableSet]
    refine add_le_add (le_of_eq ?_) (le_trans (lintegral_mono fun x ↦ ?_) (h2 R D hR' hD0 y))
    · rw [Sy, ofReal_integral_eq_lintegral_ofReal (integrable_Sy hφ hf hf1 hR' y)
        (ae_of_all _ fun x ↦ mul_nonneg (by positivity) (cw_nonneg _ _ _ _)),
        ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, cw]
      by_cases h : x ∈ Metric.closedBall y (D / 4)
      · rw [indicator_of_mem h, indicator_of_mem h]
      · rw [indicator_of_notMem h, indicator_of_notMem h, ENNReal.ofReal_zero, mul_zero]
    · refine mul_le_of_le_one_left' (pow_le_one' ?_ 2)
      rw [← ofReal_norm, ENNReal.ofReal_le_one]
      exact norm_Ext_le_one hf hf1 x
  refine (Finset.sum_le_sum fun y _ ↦ hsplit y).trans ?_
  rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ Sy_nonneg y]
  push_cast
  rw [add_mul]
  refine add_le_add ?_ ?_
  · refine (ENNReal.ofReal_le_ofReal (h1 R N hR hN φ hφ hdec f hf hf1 Y hY D hD hsep)).trans
      (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hC1.le, ENNReal.ofReal_natCast]
    rfl
  · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (Y.card : ℝ≥0∞), mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (n := R),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (Y.card : ℝ) ≤ N := by exact_mod_cast hY
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h5 : (R : ℝ) ^ 5 ≤ (R : ℝ) ^ 12 := pow_le_pow_right₀ hR1 (by norm_num)
    calc (Y.card : ℝ) * (R : ℝ) ^ 5 ≤ N * (R : ℝ) ^ 12 := by gcongr
      _ ≤ D := hDN
      _ ≤ 1 * D ^ 2 := by nlinarith
      _ ≤ R * D ^ 2 := by gcongr

/-- The thickened density. -/
private def gg (R : ℝ) (φ : P → ℝ) (f : P → ℂ) (y : P × ℝ) : ℂ := ∫ ξ, f ξ * (kk R φ ξ y : ℂ)

private theorem kk_eq_zero {R : ℝ} {φ : P → ℝ} {G : P → P} {f : P → ℂ} (hR : 1 ≤ R) (h : Phase φ G)
    (hf1 : ∀ ξ, ξ ∉ Q1 → f ξ = 0) {ξ : P}
    (hξ : f ξ ≠ 0) {y : P × ℝ} (hy : y ∉ Sh R) : kk R φ ξ y = 0 := by
  by_contra hne
  have hQ : ξ ∈ Q1 := by
    by_contra hQ
    exact hξ (hf1 ξ hQ)
  exact hy (kk_support hR h hQ hne).1

private theorem gg_support {R : ℝ} {φ : P → ℝ} {G : P → P} {f : P → ℂ} (hR : 1 ≤ R) (h : Phase φ G)
    (hf1 : ∀ ξ, ξ ∉ Q1 → f ξ = 0) {y : P × ℝ}
    (hy : y ∉ Sh R) : gg R φ f y = 0 := by
  rw [gg]
  refine (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)).trans (integral_zero _ _)
  by_cases hξ : f ξ = 0
  · simp [hξ]
  · simp [kk_eq_zero hR h hf1 hξ hy]

private theorem measurableSet_Sh (R : ℝ) : MeasurableSet (Sh R)
    := measurableSet_Q0.prod measurableSet_Icc

/-- Domination of the thickening kernel. -/
private theorem kk_dom : ∃ B : ℝ, 0 < B ∧ ∀ (R : ℝ) (_ : 1 ≤ R) (φ : P → ℝ) (G : P → P)
    (_ : Phase φ G)
    (f : P → ℂ) (_ : ∀ ξ, ξ ∉ Q1 → f ξ = 0) (ξ : P) (y : P × ℝ),
    ‖f ξ * (kk R φ ξ y : ℂ)‖ ≤ ‖f ξ‖ * (Sh R).indicator (fun _ ↦ B * R ^ 3) y := by
  obtain ⟨B, hB, hb⟩ := kk_bound
  refine ⟨B, hB, fun R hR φ G h f hf1 ξ y ↦ ?_⟩
  rw [norm_mul, Complex.norm_real]
  by_cases hξ : f ξ = 0
  · simp [hξ]
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hy : y ∈ Sh R
    · rw [indicator_of_mem hy]
      exact hb R (by linarith) φ ξ y
    · rw [indicator_of_notMem hy, kk_eq_zero hR h hf1 hξ hy, norm_zero]

private theorem integrable_ind (R c : ℝ) :
    Integrable ((Sh R).indicator fun _ ↦ c) ((volume : Measure P).prod (volume : Measure ℝ)) :=
  (integrable_indicator_iff (measurableSet_Sh R)).2 (integrableOn_const (volume_Sh_lt R).ne)

private theorem measurable_fkk {R : ℝ} {φ : P → ℝ} {f : P → ℂ} (hφ : Measurable φ) (hf : Adm f) :
    Measurable fun p : P × (P × ℝ) ↦ f p.1 * (kk R φ p.1 p.2 : ℂ) :=
  (hf.meas.comp measurable_fst).mul (Complex.measurable_ofReal.comp (measurable_kk R hφ))

private theorem integrable_fkk {R : ℝ} {φ : P → ℝ} {G : P → P} {f : P → ℂ} (hR : 1 ≤ R)
    (h : Phase φ G) (hf : Adm f)
    (hf1 : ∀ ξ, ξ ∉ Q1 → f ξ = 0) : Integrable (fun p : P × (P × ℝ) ↦ f p.1 * (kk R φ p.1 p.2 : ℂ))
      ((volume : Measure P).prod (volume.prod volume)) := by
  obtain ⟨B, _, hb⟩ := kk_dom
  exact (hf.integrable.norm.mul_prod (integrable_ind R (B * R ^ 3))).mono'
    (measurable_fkk h.meas hf).aestronglyMeasurable
    (ae_of_all _ fun p ↦ hb R hR φ G h f hf1 p.1 p.2)

private theorem measurable_gg {R : ℝ} {φ : P → ℝ} {f : P → ℂ} (hφ : Measurable φ) (hf : Adm f) :
    Measurable (gg R φ f) := by
  have h1 := (measurable_fkk (R := R) hφ hf).comp measurable_swap
  exact (StronglyMeasurable.integral_prod_right' (f := fun q : (P × ℝ) × P ↦
    f q.2 * (kk R φ q.2 q.1 : ℂ)) h1.stronglyMeasurable).measurable

private theorem integrable_gg {R : ℝ} {φ : P → ℝ} {G : P → P} {f : P → ℂ} (hR : 1 ≤ R)
    (h : Phase φ G) (hf : Adm f)
    (hf1 : ∀ ξ, ξ ∉ Q1 → f ξ = 0) : Integrable (gg R φ f) (volume.prod volume) :=
  (integrable_fkk hR h hf hf1).integral_prod_right

/-- The localised extension as an average of extensions over translated graphs. -/
private theorem gg_repr {R : ℝ} {φ : P → ℝ} {G : P → P} {f : P → ℂ} (hR : 1 ≤ R) (h : Phase φ G)
    (hf : Adm f) (hf1 : ∀ ξ, ξ ∉ Q1 → f ξ = 0) (x : V) :
    (∏ i, bh (R⁻¹ * x i)) * Ext volume (Su φ) f x =
      ∫ y, gg R φ f y * ee (dot x (Th φ y)) ∂(volume.prod volume) := by
  have hch : Measurable fun p : P × (P × ℝ) ↦ ee (dot x (Th φ p.2)) :=
    (measurable_char (measurable_Th h.meas) x).comp measurable_snd
  have hi : Integrable (fun p : P × (P × ℝ) ↦
      f p.1 * (kk R φ p.1 p.2 : ℂ) * ee (dot x (Th φ p.2)))
      ((volume : Measure P).prod (volume.prod volume)) :=
    (integrable_fkk hR h hf hf1).mul_bdd (c := 1) hch.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (norm_ee _).le)
  have e : ∀ y, gg R φ f y * ee (dot x (Th φ y)) =
      ∫ ξ, f ξ * (kk R φ ξ y : ℂ) * ee (dot x (Th φ y)) := fun y ↦ by
    rw [gg, integral_mul_const]
  simp only [e]
  rw [← integral_integral_swap hi, Ext, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [mul_assoc]
  rw [integral_const_mul, kk_char (by linarith) h.meas]
  ring

/-- Integrability of the double kernel built from a dominated kernel. -/
private theorem integrable_double_abs {K : P × (P × ℝ) → ℂ} (hK : Measurable K) {u : P → ℝ}
    (hu : Integrable u) {S : Set (P × ℝ)} {c : ℝ}
    (hS : Integrable (S.indicator fun _ ↦ c ^ 2) ((volume : Measure P).prod (volume : Measure ℝ)))
    (hb : ∀ ξ y, ‖K (ξ, y)‖ ≤ u ξ * S.indicator (fun _ ↦ c) y) :
    Integrable (fun q : (P × ℝ) × (P × P) ↦ K (q.2.1, q.1) * (starRingEnd ℂ) (K (q.2.2, q.1)))
      (((volume : Measure P).prod (volume : Measure ℝ)).prod
        ((volume : Measure P).prod (volume : Measure P))) := by
  have m1 : Measurable fun q : (P × ℝ) × (P × P) ↦ K (q.2.1, q.1) := hK.comp (by fun_prop)
  have m2 : Measurable fun q : (P × ℝ) × (P × P) ↦ K (q.2.2, q.1) := hK.comp (by fun_prop)
  have hF := m1.mul (Complex.continuous_conj.measurable.comp m2)
  refine (hS.mul_prod (hu.mul_prod hu)).mono' hF.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  rw [norm_mul, RCLike.norm_conj]
  have a1 := hb q.2.1 q.1
  have a2 := hb q.2.2 q.1
  refine (mul_le_mul a1 a2 (norm_nonneg _) ((norm_nonneg _).trans a1)).trans (le_of_eq ?_)
  by_cases hy : q.1 ∈ S
  · simp only [indicator_of_mem hy]
    ring
  · simp only [indicator_of_notMem hy]
    ring

/-- The integrand of the thickened density. -/
private def fk (R : ℝ) (φ : P → ℝ) (f : P → ℂ) (p : P × (P × ℝ)) : ℂ := f p.1 * (kk R φ p.1 p.2 : ℂ)

private theorem fk_mul_conj {R : ℝ} {φ : P → ℝ} {f : P → ℂ} (p : P × P) (y : P × ℝ) :
    fk R φ f (p.1, y) * (starRingEnd ℂ) (fk R φ f (p.2, y)) =
      f p.1 * (starRingEnd ℂ) (f p.2) * ((kk R φ p.1 y * kk R φ p.2 y : ℝ) : ℂ) := by
  simp only [fk, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

private theorem gg_eq {R : ℝ} {φ : P → ℝ} {f : P → ℂ} (y : P × ℝ) :
    gg R φ f y = ∫ ξ, fk R φ f (ξ, y) := rfl

/-- The double kernel of the thickened density. -/
private theorem integrable_double {R : ℝ} {φ : P → ℝ} {G : P → P} {f : P → ℂ} (hR : 1 ≤ R)
    (h : Phase φ G) (hf : Adm f)
    (hf1 : ∀ ξ, ξ ∉ Q1 → f ξ = 0) :
    Integrable (fun q : (P × ℝ) × (P × P) ↦ fk R φ f (q.2.1, q.1) *
      (starRingEnd ℂ) (fk R φ f (q.2.2, q.1)))
      (((volume : Measure P).prod (volume : Measure ℝ)).prod
        ((volume : Measure P).prod (volume : Measure P))) := by
  obtain ⟨B, _, hb⟩ := kk_dom
  have m : Measurable (fk R φ f) := measurable_fkk h.meas hf
  exact integrable_double_abs m hf.integrable.norm (integrable_ind R ((B * R ^ 3) ^ 2))
    (fun ξ y ↦ hb R hR φ G h f hf1 ξ y)

/-- The Fourier transform of the weight at a difference of two points of the graph. -/
private def Kw (R : ℝ) (φ : P → ℝ) (p : P × P) : ℂ :=
  ∫ x, ((Hw (R⁻¹ • x) : ℝ) : ℂ) * ee (dot x (Su φ p.1 - Su φ p.2))

private theorem gg_sq_left {R : ℝ} {φ : P → ℝ} {G : P → P} {f : P → ℂ} (hR : 1 ≤ R) (h : Phase φ G)
    (hf : Adm f) (hf1 : ∀ ξ, ξ ∉ Q1 → f ξ = 0) :
    ((∫ y, ‖gg R φ f y‖ ^ 2 ∂(volume.prod volume) : ℝ) : ℂ) =
      ∫ p : P × P, f p.1 * (starRingEnd ℂ) (f p.2) * Kw R φ p ∂(volume.prod volume) := by
  have hR0 : 0 < R := by linarith
  rw [← integral_complex_ofReal]
  have e1 : ∀ y, ((‖gg R φ f y‖ ^ 2 : ℝ) : ℂ) = ∫ p : P × P, fk R φ f (p.1, y) *
      (starRingEnd ℂ) (fk R φ f (p.2, y)) ∂(volume.prod volume) := by
    intro y
    push_cast
    rw [← Complex.mul_conj', gg_eq, ← integral_conj, ← integral_prod_mul]
  simp only [e1]
  rw [integral_integral_swap (integrable_double hR h hf hf1)]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp only [fk_mul_conj]
  rw [integral_const_mul, kk_pair hR0 h.meas, Kw]

private theorem measurable_Kw {R : ℝ} {φ : P → ℝ} (hφ : Measurable φ) : Measurable (Kw R φ) := by
  have hSu := measurable_Su hφ
  have a1 : Measurable fun q : (P × P) × V ↦ Su φ q.1.1 - Su φ q.1.2 :=
    (hSu.comp (measurable_fst.comp measurable_fst)).sub
      (hSu.comp (measurable_snd.comp measurable_fst))
  have a2 : Measurable fun q : (P × P) × V ↦ Hw (R⁻¹ • q.2) :=
    continuous_Hw.measurable.comp (measurable_snd.const_smul R⁻¹)
  have mc : Measurable fun q : (P × P) × V ↦ ((Hw (R⁻¹ • q.2) : ℝ) : ℂ) *
      ee (dot q.2 (Su φ q.1.1 - Su φ q.1.2)) :=
    (Complex.measurable_ofReal.comp a2).mul
      (continuous_ee.measurable.comp (continuous_dot.measurable.comp (measurable_snd.prodMk a1)))
  exact (StronglyMeasurable.integral_prod_right' (f := fun q : (P × P) × V ↦
    ((Hw (R⁻¹ • q.2) : ℝ) : ℂ) * ee (dot q.2 (Su φ q.1.1 - Su φ q.1.2)))
      mc.stronglyMeasurable).measurable

private theorem gg_sq_right {R : ℝ} {φ : P → ℝ} {f : P → ℂ} (hR0 : 0 < R) (hφ : Measurable φ)
    (hf : Adm f) :
    ((∫ x, ‖Ext volume (Su φ) f x‖ ^ 2 * Hw (R⁻¹ • x) : ℝ) : ℂ) =
      ∫ p : P × P, f p.1 * (starRingEnd ℂ) (f p.2) * Kw R φ p ∂(volume.prod volume) := by
  have hSu := measurable_Su hφ
  have hconj : Integrable fun η ↦ (starRingEnd ℂ) (f η) :=
    (Complex.conjLIE.integrable_comp_iff).2 hf.integrable
  have hip : Integrable (fun p : P × P ↦ f p.1 * (starRingEnd ℂ) (f p.2) * Kw R φ p)
      (volume.prod volume) := by
    refine (hf.integrable.mul_prod hconj).mul_bdd (c := ∫ x : V, ‖Hw (R⁻¹ • x)‖)
      (measurable_Kw hφ).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    rw [norm_mul, norm_ee, mul_one, Complex.norm_real]
  have hpf := pair_formula hSu hSu hf.integrable hf.integrable
    (m := fun x ↦ ((Hw (R⁻¹ • x) : ℝ) : ℂ)) (integrable_Hw hR0).ofReal
  rw [integral_prod _ hip, ← integral_complex_ofReal]
  refine Eq.trans ?_ hpf
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only
  rw [Complex.mul_conj']
  push_cast
  rfl

/-- Plancherel's identity for the thickened density. -/
private theorem gg_sq {R : ℝ} {φ : P → ℝ} {G : P → P} {f : P → ℂ} (hR : 1 ≤ R) (h : Phase φ G)
    (hf : Adm f) (hf1 : ∀ ξ, ξ ∉ Q1 → f ξ = 0) :
    ∫ y, ‖gg R φ f y‖ ^ 2 ∂(volume.prod volume) =
      ∫ x, ‖Ext volume (Su φ) f x‖ ^ 2 * Hw (R⁻¹ • x) := by
  have key := (gg_sq_left hR h hf hf1).trans (gg_sq_right (by linarith) h.meas hf).symm
  exact_mod_cast key

/-- The size of the thickened density. -/
private theorem gg_bound : ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (_ : 1 ≤ R) (φ : P → ℝ) (G : P → P)
    (_ : Phase φ G)
    (f : P → ℂ) (_ : ∀ ξ, ξ ∉ Q1 → f ξ = 0) (_ : ∀ ξ, ‖f ξ‖ ≤ 1) (y : P × ℝ),
    ‖gg R φ f y‖ ≤ C * R := by
  obtain ⟨B, hB, hb⟩ := kk_bound
  refine ⟨B, hB, fun R hR φ G h f hf1 hf2 y ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  set S := Metric.closedBall y.1 (1 / 6 * R⁻¹) with hS
  have hvol : volume S = ENNReal.ofReal ((1 / 3 * R⁻¹) ^ 2) := by
    rw [hS, Real.volume_pi_closedBall _ (by positivity)]
    simp only [Fintype.card_fin]
    congr 2
    ring
  have hzero : ∀ ξ, ξ ∉ S → f ξ * (kk R φ ξ y : ℂ) = 0 := by
    intro ξ hξ
    by_cases h0 : f ξ = 0
    · rw [h0, zero_mul]
    · have hQ : ξ ∈ Q1 := by
        by_contra hQ
        exact h0 (hf1 ξ hQ)
      have : kk R φ ξ y = 0 := by
        by_contra hne
        exact hξ (by simpa [hS, dist_eq_norm] using (kk_support hR h hQ hne).2)
      rw [this, Complex.ofReal_zero, mul_zero]
  rw [gg, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine (norm_setIntegral_le_of_norm_le_const (C := B * R ^ 3) (by rw [hvol]; simp)
    fun ξ _ ↦ ?_).trans ?_
  · rw [norm_mul, Complex.norm_real]
    calc _ ≤ 1 * (B * R ^ 3) := mul_le_mul (hf2 ξ) (hb R hR0 φ ξ y) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]
    have : B * R ^ 3 * (1 / 3 * R⁻¹) ^ 2 = 1 / 9 * (B * R) := by field_simp; norm_num
    rw [this]
    nlinarith [mul_pos hB hR0]

/-! ### A covering lemma for finite sets of unit cubes -/

/-- A lattice point as a point of space. -/
private def em (m : Fin 3 → ℤ) : V := fun i ↦ (m i : ℝ)

/-- The number of points of `A` within distance `ρ` of `m`. -/
private def cnt (A : Finset (Fin 3 → ℤ)) (ρ : ℝ) (m : Fin 3 → ℤ) : ℕ :=
  (A.filter fun m' ↦ ‖em m' - em m‖ ≤ ρ).card

/-- Maximal separated subsets. -/
private theorem exists_sep (A : Finset (Fin 3 → ℤ)) (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ Y ⊆ A,
    (∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → ρ < ‖em y - em z‖) ∧ ∀ a ∈ A, ∃ y ∈ Y, ‖em a - em y‖ ≤ ρ := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, le_rfl, by simp, by simp⟩
  | insert a A _ ih =>
    obtain ⟨Y, hYA, hsep, hcov⟩ := ih
    by_cases h : ∃ y ∈ Y, ‖em a - em y‖ ≤ ρ
    · refine ⟨Y, hYA.trans (Finset.subset_insert _ _), hsep, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact h
      · exact hcov b hb
    · push Not at h
      refine ⟨insert a Y, Finset.insert_subset_insert _ hYA, fun y hy z hz hyz ↦ ?_, fun b hb ↦ ?_⟩
      · rcases Finset.mem_insert.1 hy with h1 | h1 <;> rcases Finset.mem_insert.1 hz with h2 | h2
        · exact absurd (h1.trans h2.symm) hyz
        · rw [h1]
          exact h z h2
        · rw [h2, norm_sub_rev]
          exact h y h1
        · exact hsep y h1 z h2 hyz
      · rcases Finset.mem_insert.1 hb with rfl | hb
        · exact ⟨b, Finset.mem_insert_self _ _, by simpa using hρ⟩
        · obtain ⟨y, hy, h1⟩ := hcov b hb
          exact ⟨y, Finset.mem_insert_of_mem hy, h1⟩

/-- A finite set is captured, up to a small power, by one sparse family of balls. -/
private theorem covering {A : Finset (Fin 3 → ℤ)} (hA : A.Nonempty) {J : ℕ} (hJ : 0 < J) (ρ : ℕ → ℝ)
    (hρ : ∀ k, 0 ≤ ρ k) : ∃ k < J, ∃ Y ⊆ A,
    (∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → ρ (k + 1) < ‖em y - em z‖) ∧
    (A.card : ℝ) ≤ J * ((A.card : ℝ) ^ (1 / (J : ℝ)) * ∑ y ∈ Y, (cnt A (ρ k) y : ℝ)) := by
  set N : ℝ := (A.card : ℝ) with hN
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact_mod_cast hA.card_pos
  have hN0 : 0 < N := by linarith
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  set t := N ^ (1 / (J : ℝ)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hN0 _
  have htJ : t ^ J = N := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, one_div_mul_cancel hJ'.ne', Real.rpow_one]
  classical
  let B : ℕ → Finset (Fin 3 → ℤ) := fun k ↦
    A.filter fun m ↦ (cnt A (ρ (k + 1)) m : ℝ) ≤ t * cnt A (ρ k) m
  -- every point is good at some scale
  have hgood : ∀ m ∈ A, ∃ k < J, m ∈ B k := by
    intro m hm
    by_contra hcon
    push Not at hcon
    have hgrow : ∀ k < J, t * (cnt A (ρ k) m : ℝ) < cnt A (ρ (k + 1)) m := by
      intro k hk
      by_contra h
      push Not at h
      exact hcon k hk (Finset.mem_filter.2 ⟨hm, h⟩)
    have h0 : (1 : ℝ) ≤ cnt A (ρ 0) m := by
      have : 0 < cnt A (ρ 0) m :=
        Finset.card_pos.2 ⟨m, Finset.mem_filter.2 ⟨hm, by simpa using hρ 0⟩⟩
      exact_mod_cast this
    have hind : ∀ k ≤ J, t ^ k ≤ cnt A (ρ k) m := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa using h0
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hgrow k (by omega)
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left h1 ht0.le).trans h2.le
    obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
    have h1 := hind j (by omega)
    have h2 := hgrow j (by omega)
    have h3 : (cnt A (ρ (j + 1)) m : ℝ) ≤ N := by
      rw [hN]
      exact_mod_cast Finset.card_filter_le _ _
    have h4 : N ≤ t * cnt A (ρ j) m := by
      rw [← htJ, pow_succ']
      exact mul_le_mul_of_nonneg_left h1 ht0.le
    linarith
  -- a scale at which many points are good
  obtain ⟨k, hk, hBk⟩ : ∃ k < J, N ≤ J * ((B k).card : ℝ) := by
    by_contra hcon
    push Not at hcon
    have hsub : A ⊆ (Finset.range J).biUnion B := fun m hm ↦ by
      obtain ⟨k, hk, h⟩ := hgood m hm
      exact Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, h⟩
    have h1 : N ≤ ∑ k ∈ Finset.range J, ((B k).card : ℝ) := by
      rw [hN]
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ k ∈ Finset.range J, ((B k).card : ℝ) < ∑ _k ∈ Finset.range J, N / J := by
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hJ⟩ fun k hk ↦ ?_
      rw [lt_div_iff₀ hJ', mul_comm]
      exact hcon k (Finset.mem_range.1 hk)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hJ'.ne'] at h2
    linarith
  obtain ⟨Y, hYB, hsep, hcov⟩ := exists_sep (B k) (ρ (k + 1)) (hρ _)
  refine ⟨k, hk, Y, hYB.trans (Finset.filter_subset _ _), hsep, hBk.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hJ'.le
  have h1 : ((B k).card : ℝ) ≤ ∑ y ∈ Y, (cnt A (ρ (k + 1)) y : ℝ) := by
    have hsub : B k ⊆ Y.biUnion fun y ↦ A.filter fun m' ↦ ‖em m' - em y‖ ≤ ρ (k + 1) := by
      intro m hm
      obtain ⟨y, hy, h⟩ := hcov m hm
      exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hm).1, h⟩⟩
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine h1.trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y hy ↦ (Finset.mem_filter.1 (hYB hy)).2

/-! ### Unit cubes -/

/-- The unit cube with corner `m`. -/
private def cube (m : Fin 3 → ℤ) : Set V := {x | ∀ i, ⌊x i⌋ = m i}

private theorem measurableSet_cube (m : Fin 3 → ℤ) : MeasurableSet (cube m) := by
  have : cube m = ⋂ i, (fun x : V ↦ ⌊x i⌋) ⁻¹' {m i} := by
    ext x
    simp [cube]
  rw [this]
  exact MeasurableSet.iInter fun i ↦
    (Int.measurable_floor.comp (measurable_pi_apply i)) (measurableSet_singleton _)

private theorem cube_disjoint {m m' : Fin 3 → ℤ} (h : m ≠ m') : Disjoint (cube m) (cube m') := by
  rw [Set.disjoint_left]
  intro x h1 h2
  exact h (funext fun i ↦ (h1 i).symm.trans (h2 i))

private theorem mem_cube_dist {m : Fin 3 → ℤ} {x : V} (hx : x ∈ cube m) : ‖x - em m‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
  have h1 := Int.floor_le (x i)
  have h2 := Int.lt_floor_add_one (x i)
  rw [hx i] at h1 h2
  rw [Pi.sub_apply, em, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private theorem iUnion_cube : ⋃ m, cube m = univ := by
  refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨fun i ↦ ⌊x i⌋, fun i ↦ rfl⟩

/-- The unit cubes with corners in a ball lie in a slightly larger ball. -/
private theorem sum_cubes_le (A : Finset (Fin 3 → ℤ)) {ρ : ℝ} (y : Fin 3 → ℤ) (F : V → ℝ≥0∞) :
    ∑ m ∈ A.filter (fun m' ↦ ‖em m' - em y‖ ≤ ρ), ∫⁻ x in cube m, F x ≤
      ∫⁻ x in Metric.closedBall (em y) (ρ + 1), F x := by
  rw [← lintegral_biUnion_finset (fun m _ m' _ h ↦ cube_disjoint h)
    fun m _ ↦ measurableSet_cube m]
  refine lintegral_mono_set (iUnion₂_subset fun m hm x hx ↦ ?_)
  rw [mem_closedBall_iff_norm]
  have h1 := mem_cube_dist hx
  have h2 := (Finset.mem_filter.1 hm).2
  have e : x - em y = (x - em m) + (em m - em y) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

private theorem gg_sq_enorm {R : ℝ} {φ : P → ℝ} {G : P → P} {f : P → ℂ} (hR : 1 ≤ R) (h : Phase φ G)
    (hf : Adm f) (hf1 : ∀ ξ, ξ ∉ Q1 → f ξ = 0) :
    ∫⁻ y, ‖gg R φ f y‖ₑ ^ 2 ∂(volume.prod volume) =
      ∫⁻ x, ‖Ext volume (Su φ) f x‖ₑ ^ 2 * ENNReal.ofReal (Hw (R⁻¹ • x)) := by
  have hR0 : 0 < R := by linarith
  have mg := measurable_gg (R := R) h.meas hf
  have mE := measurable_Ext_adm h.meas hf
  have h1 := gg_sq hR h hf hf1
  have i1 : Integrable (fun x ↦ ‖Ext volume (Su φ) f x‖ ^ 2 * Hw (R⁻¹ • x)) := by
    refine (integrable_Hw hR0).bdd_mul (c := (∫ ξ, ‖f ξ‖) ^ 2) (by fun_prop)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_Ext_le _ _ _ x) 2
  have i2 : Integrable (fun y ↦ ‖gg R φ f y‖ ^ 2) (volume.prod volume) := by
    obtain ⟨B, _, hb⟩ := kk_dom
    have hbd : ∀ y, ‖gg R φ f y‖ ≤ (∫ ξ, ‖f ξ‖) * (B * R ^ 3) := by
      intro y
      refine (norm_integral_le_of_norm_le (hf.integrable.norm.mul_const (B * R ^ 3))
        (ae_of_all _ fun ξ ↦ (hb R hR φ G h f hf1 ξ y).trans ?_)).trans (le_of_eq ?_)
      · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact indicator_le_self' (fun _ _ ↦ by positivity) _
      · rw [integral_mul_const]
    have : ∀ y, ‖gg R φ f y‖ ^ 2 = ‖gg R φ f y‖ * ‖gg R φ f y‖ := fun y ↦ sq _
    simp only [this]
    exact (integrable_gg hR h hf hf1).norm.bdd_mul (c := (∫ ξ, ‖f ξ‖) * (B * R ^ 3))
      mg.norm.aestronglyMeasurable (ae_of_all _ fun y ↦ by simpa using hbd y)
  have e1 : ∫⁻ y, ‖gg R φ f y‖ₑ ^ 2 ∂(volume.prod volume) =
      ENNReal.ofReal (∫ y, ‖gg R φ f y‖ ^ 2 ∂(volume.prod volume)) := by
    rw [ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun y ↦ by positivity)]
    refine lintegral_congr fun y ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have e2 : ∫⁻ x, ‖Ext volume (Su φ) f x‖ₑ ^ 2 * ENNReal.ofReal (Hw (R⁻¹ • x)) =
      ENNReal.ofReal (∫ x, ‖Ext volume (Su φ) f x‖ ^ 2 * Hw (R⁻¹ • x)) := by
    rw [ofReal_integral_eq_lintegral_ofReal i1
      (ae_of_all _ fun x ↦ mul_nonneg (by positivity) (Hw_nonneg _))]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [e1, e2, h1]

/-- A slice of the thickened density. -/
private theorem slice_adm {R : ℝ} {φ : P → ℝ} {G : P → P} {f : P → ℂ} (hR : 1 ≤ R) (h : Phase φ G)
    (hf : Adm f) (hf1 : ∀ ξ, ξ ∉ Q1 → f ξ = 0) (hf2 : ∀ ξ, ‖f ξ‖ ≤ 1) (t : ℝ) :
    Adm fun η ↦ gg R φ f (η, t) := by
  obtain ⟨C, _, hb⟩ := gg_bound
  refine ⟨(measurable_gg h.meas hf).comp (measurable_id.prodMk measurable_const),
    ⟨C * R, fun η ↦ hb R hR φ G h f hf1 hf2 (η, t)⟩, fun η hη ↦ ?_⟩
  exact gg_support hR h hf1 fun hmem ↦ hη hmem.1

/-- The pointwise bound of the extension by the extensions of the slices. -/
private theorem slice_bound {R : ℝ} {φ : P → ℝ} {G : P → P} {f : P → ℂ} (hR : 1 ≤ R) (h : Phase φ G)
    (hf : Adm f) (hf1 : ∀ ξ, ξ ∉ Q1 → f ξ = 0) {x : V}
    (hx : x ∈ Metric.closedBall (0 : V) R) :
    ‖Ext volume (Su φ) f x‖ₑ ≤ ∫⁻ t in Icc (-(2 * R⁻¹)) (2 * R⁻¹),
      ‖Ext volume (Su φ) (fun η ↦ gg R φ f (η, t)) x‖ₑ := by
  have hR0 : 0 < R := by linarith
  have hW : 1 ≤ ‖∏ i, bh (R⁻¹ * x i)‖ := by
    rw [norm_prod]
    refine Finset.one_le_prod₀ fun i _ ↦ bump_spec.2.2.2.2.2.1 _ ?_
    rw [abs_mul, abs_of_pos (inv_pos.2 hR0), inv_mul_le_one₀ hR0]
    exact (norm_le_pi_norm x i).trans (by simpa using hx)
  have h1 : ‖Ext volume (Su φ) f x‖ₑ ≤ ‖(∏ i, bh (R⁻¹ * x i)) * Ext volume (Su φ) f x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_mul]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (norm_nonneg _) hW)
  refine h1.trans ?_
  have hch : Measurable fun y : P × ℝ ↦ ee (dot x (Th φ y)) :=
    measurable_char (measurable_Th h.meas) x
  have hi : Integrable (fun y : P × ℝ ↦ gg R φ f y * ee (dot x (Th φ y))) (volume.prod volume) :=
    (integrable_gg hR h hf hf1).mul_bdd (c := 1) hch.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (norm_ee _).le)
  rw [gg_repr hR h hf hf1, integral_prod_symm _ hi]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_indicator measurableSet_Icc]
  refine lintegral_mono fun t ↦ ?_
  by_cases ht : t ∈ Icc (-(2 * R⁻¹)) (2 * R⁻¹)
  · rw [indicator_of_mem ht]
    refine le_of_eq ?_
    have e : ∀ η, gg R φ f (η, t) * ee (dot x (Th φ (η, t))) =
        gg R φ f (η, t) * ee (dot x (Su φ η)) * ee (x 2 * t) := by
      intro η
      rw [mul_assoc, ← ee_add]
      congr 2
      simp only [dot, Th, Su, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    simp only [e]
    rw [integral_mul_const, eNorm_mul, enorm_ee, mul_one]
    rfl
  · rw [indicator_of_notMem ht]
    have e : ∀ η, gg R φ f (η, t) * ee (dot x (Th φ (η, t))) = 0 := fun η ↦ by
      rw [gg_support hR h hf1 fun hmem ↦ ht hmem.2, zero_mul]
    simp [e]

/-- The `L^{7/2}` mass of the slices, for an abstract function on the product. -/
private theorem slices_mass {g : P × ℝ → ℂ} (hg : Measurable g) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hb : ∀ y, ‖g y‖ₑ ≤ c) :
    (Measurable fun t ↦ mass fun η ↦ g (η, t)) ∧ ∫⁻ t, mass (fun η ↦ g (η, t)) ≤
      c ^ (3 / 2 : ℝ) * ∫⁻ y, ‖g y‖ₑ ^ 2 ∂(volume.prod volume) := by
  have m1 : Measurable fun y : P × ℝ ↦ ‖g y‖ₑ ^ (7 / 2 : ℝ) := by fun_prop
  have m2 : Measurable fun y : P × ℝ ↦ ‖g y‖ₑ ^ 2 := by fun_prop
  refine ⟨m1.lintegral_prod_left', ?_⟩
  rw [lintegral_prod_symm _ m2.aemeasurable, ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun t ↦ ?_
  rw [mass, ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun η ↦ ?_
  have e : (7 / 2 : ℝ) = 3 / 2 + (2 : ℕ) := by norm_num
  rw [e, ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ENNReal.rpow_natCast]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (hb (η, t)) (by norm_num)) _

/-- Joint measurability of the extensions of the slices. -/
private theorem measurable_slices {φ : P → ℝ} (hφ : Measurable φ) {g : P × ℝ → ℂ}
    (hg : Measurable g) :
    Measurable fun q : V × ℝ ↦ Ext volume (Su φ) (fun η ↦ g (η, q.2)) q.1 := by
  have hSu := measurable_Su hφ
  have m1 : Measurable fun z : (V × ℝ) × P ↦ g (z.2, z.1.2) * ee (dot z.1.1 (Su φ z.2)) :=
    (hg.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
      (continuous_ee.measurable.comp (continuous_dot.measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk (hSu.comp measurable_snd))))
  exact (StronglyMeasurable.integral_prod_right' (f := fun z : (V × ℝ) × P ↦
    g (z.2, z.1.2) * ee (dot z.1.1 (Su φ z.2))) m1.stronglyMeasurable).measurable

private theorem thick_const {C R : ℝ} (hC : 0 < C) (hR0 : 0 < R) :
    ENNReal.ofReal (4 * R⁻¹) ^ (5 / 2 : ℝ) * ENNReal.ofReal (C * R) ^ (3 / 2 : ℝ) =
      ENNReal.ofReal (4 ^ (5 / 2 : ℝ) * C ^ (3 / 2 : ℝ)) * ENNReal.ofReal R⁻¹ := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hC.le hR0.le]
  have e1 : (R⁻¹ : ℝ) ^ (5 / 2 : ℝ) * R ^ (3 / 2 : ℝ) = R⁻¹ := by
    rw [Real.inv_rpow hR0.le, ← Real.rpow_neg hR0.le, ← Real.rpow_add hR0]
    norm_num
    exact Real.rpow_neg_one R
  calc _ = 4 ^ (5 / 2 : ℝ) * C ^ (3 / 2 : ℝ) * ((R⁻¹ : ℝ) ^ (5 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) := by
        ring
    _ = _ := by rw [e1]

/-- An abstract form of the passage from slices to the whole function. -/
private theorem slices_combine {φ : P → ℝ} {G : P → P} (h : Phase φ G) {R : ℝ} {M : ℝ≥0∞}
    (hL : Loc R M)
    {F : V → ℂ} {g : P × ℝ → ℂ} (hg : Measurable g) (hadm : ∀ t, Adm fun η ↦ g (η, t)) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hb : ∀ y, ‖g y‖ₑ ≤ c) {I : Set ℝ}
    (hI : volume I ≠ ⊤) (hF : ∀ x ∈ Metric.closedBall (0 : V) R,
      ‖F x‖ₑ ≤ ∫⁻ t in I, ‖Ext volume (Su φ) (fun η ↦ g (η, t)) x‖ₑ) :
    ∫⁻ x in Metric.closedBall 0 R, ‖F x‖ₑ ^ (7 / 2 : ℝ) ≤ volume I ^ (5 / 2 : ℝ) *
      (M * (c ^ (3 / 2 : ℝ) * ∫⁻ y, ‖g y‖ₑ ^ 2 ∂(volume.prod volume))) := by
  set E : V × ℝ → ℂ := fun q ↦ Ext volume (Su φ) (fun η ↦ g (η, q.2)) q.1 with hE
  have mE : Measurable E := measurable_slices h.meas hg
  have hB : MeasurableSet (Metric.closedBall (0 : V) R) := Metric.isClosed_closedBall.measurableSet
  obtain ⟨mm, hmass⟩ := slices_mass hg hc hb
  have hIt : volume I ^ (5 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hI
  have p1 : ∀ x ∈ Metric.closedBall (0 : V) R, ‖F x‖ₑ ^ (7 / 2 : ℝ) ≤
      volume I ^ (5 / 2 : ℝ) * ∫⁻ t in I, ‖E (x, t)‖ₑ ^ (7 / 2 : ℝ) := by
    intro x hx
    refine (ENNReal.rpow_le_rpow (hF x hx) (by norm_num)).trans ?_
    have hj := jensen_weight (μ := volume.restrict I) (q := 7 / 2) (by norm_num)
      (a := fun _ ↦ 1) (b := fun t ↦ ‖E (x, t)‖ₑ) measurable_const (by fun_prop)
    simp only [one_mul, lintegral_const, Measure.restrict_apply_univ] at hj
    norm_num at hj
    norm_num
    exact hj
  calc _ ≤ ∫⁻ x in Metric.closedBall 0 R, volume I ^ (5 / 2 : ℝ) *
          ∫⁻ t in I, ‖E (x, t)‖ₑ ^ (7 / 2 : ℝ) := setLIntegral_mono' hB p1
    _ = volume I ^ (5 / 2 : ℝ) * ∫⁻ t in I, ∫⁻ x in Metric.closedBall 0 R,
          ‖E (x, t)‖ₑ ^ (7 / 2 : ℝ) := by
        rw [lintegral_const_mul' _ _ hIt,
          lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
    _ ≤ volume I ^ (5 / 2 : ℝ) * ∫⁻ t in I, M * mass (fun η ↦ g (η, t)) :=
        mul_le_mul_right (lintegral_mono fun t ↦ hL φ G h _ (hadm t)) _
    _ ≤ volume I ^ (5 / 2 : ℝ) * (M * ∫⁻ t, mass (fun η ↦ g (η, t))) := by
        refine mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)) _
        exact lintegral_const_mul M mm
    _ ≤ _ := mul_le_mul_right (mul_le_mul_right hmass _) _

/-- The local estimate transferred to a ball, with the localised energy on the right. -/
private theorem thick : ∃ C : ℝ≥0, ∀ (R : ℝ) (_ : 1 ≤ R) (M : ℝ≥0∞) (_ : Loc R M) (φ : P → ℝ)
    (G : P → P) (_ : Phase φ G) (f : P → ℂ) (_ : Adm f) (_ : ∀ ξ, ξ ∉ Q1 → f ξ = 0)
    (_ : ∀ ξ, ‖f ξ‖ ≤ 1),
    ∫⁻ x in Metric.closedBall 0 R, ‖Ext volume (Su φ) f x‖ₑ ^ (7 / 2 : ℝ) ≤
      C * M * ENNReal.ofReal R⁻¹ *
        ∫⁻ x, ‖Ext volume (Su φ) f x‖ₑ ^ 2 * ENNReal.ofReal (Hw (R⁻¹ • x)) := by
  obtain ⟨C, hC, hb⟩ := gg_bound
  refine ⟨(4 ^ (5 / 2 : ℝ) * C ^ (3 / 2 : ℝ)).toNNReal, fun R hR M hL φ G h f hf hf1 hf2 ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have hIv : volume (Icc (-(2 * R⁻¹)) (2 * R⁻¹)) = ENNReal.ofReal (4 * R⁻¹) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have hbe : ∀ y, ‖gg R φ f y‖ₑ ≤ ENNReal.ofReal (C * R) := fun y ↦ by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb R hR φ G h f hf1 hf2 y)
  have key := slices_combine h hL (F := Ext volume (Su φ) f) (measurable_gg (R := R) h.meas hf)
    (slice_adm hR h hf hf1 hf2) ENNReal.ofReal_ne_top hbe (by rw [hIv]; exact ENNReal.ofReal_ne_top)
    (fun x hx ↦ slice_bound hR h hf hf1 hx)
  rw [hIv, gg_sq_enorm hR h hf hf1] at key
  refine key.trans (le_of_eq ?_)
  set X := ∫⁻ x, ‖Ext volume (Su φ) f x‖ₑ ^ 2 * ENNReal.ofReal (Hw (R⁻¹ • x))
  calc _ = (ENNReal.ofReal (4 * R⁻¹) ^ (5 / 2 : ℝ) * ENNReal.ofReal (C * R) ^ (3 / 2 : ℝ)) *
        M * X := by ring
    _ = _ := by
        rw [thick_const hC hR0]
        change _ = ENNReal.ofReal (4 ^ (5 / 2 : ℝ) * C ^ (3 / 2 : ℝ)) * M * _ * _
        ring

/-! ### Counting cubes on which the extension is large -/

private theorem lintegral_ball_shift (F : V → ℝ≥0∞) (y : V) (R : ℝ) :
    ∫⁻ x in Metric.closedBall y R, F x = ∫⁻ x in Metric.closedBall 0 R, F (x + y) := by
  rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet,
    ← lintegral_indicator Metric.isClosed_closedBall.measurableSet, lintegral_shift _ y]
  refine lintegral_congr fun x ↦ ?_
  have hiff : x + y ∈ Metric.closedBall y R ↔ x ∈ Metric.closedBall (0 : V) R := by
    simp [dist_eq_norm]
  by_cases hx : x ∈ Metric.closedBall (0 : V) R
  · rw [indicator_of_mem hx, indicator_of_mem (hiff.2 hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem fun h ↦ hx (hiff.1 h)]

/-- The localised estimate on a ball with an arbitrary centre. -/
private theorem thick_at : ∃ C : ℝ≥0, ∀ (R : ℝ) (_ : 1 ≤ R) (M : ℝ≥0∞) (_ : Loc R M) (φ : P → ℝ)
    (G : P → P) (_ : Phase φ G) (f : P → ℂ) (_ : Adm f) (_ : ∀ ξ, ξ ∉ Q1 → f ξ = 0)
    (_ : ∀ ξ, ‖f ξ‖ ≤ 1) (y : V),
    ∫⁻ x in Metric.closedBall y R, ‖Ext volume (Su φ) f x‖ₑ ^ (7 / 2 : ℝ) ≤
      C * M * ENNReal.ofReal R⁻¹ *
        ∫⁻ x, ‖Ext volume (Su φ) f x‖ₑ ^ 2 * ENNReal.ofReal (Hw (R⁻¹ • (x - y))) := by
  obtain ⟨C, hC⟩ := thick
  refine ⟨C, fun R hR M hL φ G h f hf hf1 hf2 y ↦ ?_⟩
  have key := hC R hR M hL φ G h (modu (Su φ) y f) (hf.modu (measurable_Su h.meas) y)
    (fun ξ hξ ↦ (modu_eq_zero _ _ _ _).2 (hf1 ξ hξ)) (fun ξ ↦ (norm_modu _ _ _ _).le.trans (hf2 ξ))
  simp only [Ext_modu] at key
  rw [lintegral_ball_shift, lintegral_shift (fun x ↦ ‖Ext volume (Su φ) f x‖ₑ ^ 2 *
    ENNReal.ofReal (Hw (R⁻¹ • (x - y)))) y]
  simp only [add_sub_cancel_right]
  exact key

/-- The local estimate summed over a sparse family of balls. -/
private theorem sparse_sum {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ≥0, ∀ (R N : ℕ) (_ : 0 < R) (_ : 0 < N)
    (φ : P → ℝ) (G : P → P) (_ : Phase φ G) (_ : Decay φ) (f : P → ℂ) (_ : Adm f)
    (_ : ∀ ξ, ξ ∉ Q1 → f ξ = 0) (_ : ∀ ξ, ‖f ξ‖ ≤ 1) (Y : Finset V) (_ : Y.card ≤ N) (D : ℝ)
    (_ : 2 * (N : ℝ) ^ 4 * (R : ℝ) ^ 12 ≤ D) (_ : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → D ≤ ‖y - z‖),
    ∑ y ∈ Y, ∫⁻ x in Metric.closedBall y R, ‖Ext volume (Su φ) f x‖ₑ ^ (7 / 2 : ℝ) ≤
      C * ENNReal.ofReal ((R : ℝ) ^ ε) := by
  obtain ⟨C1, h1⟩ := local_estimate hε
  obtain ⟨C2, h2⟩ := thick_at
  obtain ⟨C3, h3⟩ := sparse_sq
  refine ⟨C2 * C1 * C3, fun R N hR hN φ G h hdec f hf hf1 hf2 Y hY D hD hsep ↦ ?_⟩
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  refine (Finset.sum_le_sum fun y _ ↦ h2 R hR1 _ (h1 R hR1) φ G h f hf hf1 hf2 y).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right (h3 R N hR hN φ h.meas hdec f hf hf2 Y hY D hD hsep) _).trans
    (le_of_eq ?_)
  calc _ = C2 * C1 * C3 * ENNReal.ofReal ((R : ℝ) ^ ε) *
        (ENNReal.ofReal (R : ℝ)⁻¹ * ENNReal.ofReal (R : ℝ)) := by
        rw [ENNReal.ofReal_natCast]
        ring
    _ = _ := by
        rw [ofReal_inv_mul hR', mul_one]
        push_cast
        rfl

/-- The radii used in the covering lemma. -/
private def rad (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * N ^ 4 * (rad N k + 1) ^ 12

private theorem rad_le {N : ℕ} (hN : 0 < N) (k : ℕ) : rad N k + 1 ≤ (4 * N) ^ 20 ^ k := by
  induction k with
  | zero =>
    simp only [rad, pow_zero, pow_one]
    omega
  | succ k ih =>
    have h4 : 1 ≤ 4 * N := by omega
    have hr : 1 ≤ (rad N k + 1) ^ 12 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hN4 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ hN
    have h1 : 2 * N ^ 4 * (rad N k + 1) ^ 12 + 1 ≤ (4 * N) ^ 4 * (rad N k + 1) ^ 12 := by
      have : (4 * N) ^ 4 = 256 * N ^ 4 := by ring
      rw [this]
      nlinarith [Nat.mul_le_mul hN4 hr]
    calc rad N (k + 1) + 1 = 2 * N ^ 4 * (rad N k + 1) ^ 12 + 1 := rfl
      _ ≤ (4 * N) ^ 4 * (rad N k + 1) ^ 12 := h1
      _ ≤ (4 * N) ^ 4 * ((4 * N) ^ 20 ^ k) ^ 12 := by gcongr
      _ = (4 * N) ^ (4 + 20 ^ k * 12) := by rw [← pow_mul, ← pow_add]
      _ ≤ (4 * N) ^ 20 ^ (k + 1) := by
          refine Nat.pow_le_pow_right h4 ?_
          have : 1 ≤ 20 ^ k := Nat.one_le_pow _ _ (by norm_num)
          rw [pow_succ]
          omega

private theorem em_injective : Function.Injective em := fun m m' h ↦ by
  ext i
  have := congrFun h i
  simp only [em] at this
  exact_mod_cast this

/-- The local mass of an extension on a unit cube. -/
private def am (φ : P → ℝ) (f : P → ℂ) (m : Fin 3 → ℤ) : ℝ≥0∞ :=
  ∫⁻ x in cube m, ‖Ext volume (Su φ) f x‖ₑ ^ (7 / 2 : ℝ)

/-- A weak type bound for the number of cubes on which the extension is large. -/
private theorem count_bound (J : ℕ) (hJ : 0 < J) : ∃ C : ℝ, 0 < C ∧ ∀ (φ : P → ℝ) (G : P → P)
    (_ : Phase φ G) (_ : Decay φ) (f : P → ℂ) (_ : Adm f) (_ : ∀ ξ, ξ ∉ Q1 → f ξ = 0)
    (_ : ∀ ξ, ‖f ξ‖ ≤ 1) (A : Finset (Fin 3 → ℤ)) (μ : ℝ) (_ : 0 < μ)
    (_ : ∀ m ∈ A, ENNReal.ofReal μ ≤ am φ f m),
    (A.card : ℝ) * μ ≤ C * (A.card : ℝ) ^ (2 / (J : ℝ)) := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  set ε : ℝ := 1 / (J * 20 ^ J) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := sparse_sum hε0
  refine ⟨J * (C + 1) * 4 ^ (1 / (J : ℝ)), by positivity,
    fun φ G h hdec f hf hf1 hf2 A μ hμ hA ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have : (2 / (J : ℝ)) ≠ 0 := by positivity
    simp [Real.zero_rpow this]
  have hN : 0 < A.card := hne.card_pos
  have hN0 : (0 : ℝ) < A.card := by exact_mod_cast hN
  obtain ⟨k, hk, Y, hYA, hsep, hcov⟩ := covering hne hJ (fun k ↦ (rad A.card k : ℝ))
    fun k ↦ Nat.cast_nonneg _
  set R := rad A.card k + 1 with hR
  -- the mass captured by the balls
  have h1 : ENNReal.ofReal (μ * ∑ y ∈ Y, (cnt A (rad A.card k) y : ℝ)) ≤
      C * ENNReal.ofReal ((R : ℝ) ^ ε) := by
    have h2 := hC R A.card (Nat.succ_pos _) hN φ G h hdec f hf hf1 hf2 (Y.image em)
      (Finset.card_image_le.trans (Finset.card_le_card hYA)) (rad A.card (k + 1)) (by
        rw [rad]
        push_cast [hR]
        exact le_rfl) (by
        intro y hy z hz hyz
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 hz
        exact (hsep m hm m' hm' fun h ↦ hyz (by rw [h])).le)
    rw [Finset.sum_image fun x _ y _ h ↦ em_injective h] at h2
    refine le_trans ?_ h2
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun y _ ↦ by positivity]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have h3 := sum_cubes_le A (ρ := (rad A.card k : ℝ)) y
      fun x ↦ ‖Ext volume (Su φ) f x‖ₑ ^ (7 / 2 : ℝ)
    have e : ((R : ℕ) : ℝ) = (rad A.card k : ℝ) + 1 := by rw [hR]; push_cast; ring
    rw [e]
    refine le_trans ?_ h3
    have h4 := Finset.card_nsmul_le_sum (A.filter fun m' ↦ ‖em m' - em y‖ ≤ (rad A.card k : ℝ))
      (am φ f) (ENNReal.ofReal μ) fun m hm ↦ hA m (Finset.mem_filter.1 hm).1
    refine le_trans (le_of_eq ?_) h4
    rw [nsmul_eq_mul, mul_comm μ, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rfl
  have hRε : (R : ℝ) ^ ε ≤ (4 * (A.card : ℝ)) ^ (1 / (J : ℝ)) := by
    have h2 : (R : ℝ) ≤ (4 * (A.card : ℝ)) ^ (20 ^ J : ℕ) := by
      have h3 : R ≤ (4 * A.card) ^ 20 ^ J := (rad_le hN k).trans
        (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) hk.le))
      exact_mod_cast h3
    calc (R : ℝ) ^ ε ≤ ((4 * (A.card : ℝ)) ^ (20 ^ J : ℕ)) ^ ε :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h2 hε0.le
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1
          rw [hε]
          push_cast
          field_simp
  have h2 : μ * ∑ y ∈ Y, (cnt A (rad A.card k) y : ℝ) ≤
      (C + 1) * (4 * (A.card : ℝ)) ^ (1 / (J : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at h1
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    refine h3.trans ?_
    have h4 : (0 : ℝ) ≤ (4 * (A.card : ℝ)) ^ (1 / (J : ℝ)) := by positivity
    calc (C : ℝ) * (R : ℝ) ^ ε ≤ C * (4 * (A.card : ℝ)) ^ (1 / (J : ℝ)) := by gcongr
      _ ≤ _ := by nlinarith
  have hpow : (A.card : ℝ) ^ (2 / (J : ℝ)) =
      (A.card : ℝ) ^ (1 / (J : ℝ)) * (A.card : ℝ) ^ (1 / (J : ℝ)) := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have hp0 : 0 ≤ (A.card : ℝ) ^ (1 / (J : ℝ)) := by positivity
  calc (A.card : ℝ) * μ ≤ J * ((A.card : ℝ) ^ (1 / (J : ℝ)) *
        ∑ y ∈ Y, (cnt A (rad A.card k) y : ℝ)) * μ := mul_le_mul_of_nonneg_right hcov hμ.le
    _ = J * (A.card : ℝ) ^ (1 / (J : ℝ)) * (μ * ∑ y ∈ Y, (cnt A (rad A.card k) y : ℝ)) := by ring
    _ ≤ J * (A.card : ℝ) ^ (1 / (J : ℝ)) * ((C + 1) * (4 * (A.card : ℝ)) ^ (1 / (J : ℝ))) := by
        gcongr
    _ = _ := by
        rw [Real.mul_rpow (by norm_num) hN0.le, hpow]
        ring

/-! ### Summation over unit cubes -/

private theorem norm_ee_sub_le (s t : ℝ) : ‖ee s - ee t‖ ≤ 2 * Real.pi * |s - t| := by
  have h1 : ee s = ee t * ee (s - t) := by rw [← ee_add]; congr 1; ring
  have h2 : ee (s - t) = Complex.exp (Complex.I * ((2 * Real.pi * (s - t) : ℝ) : ℂ)) := by
    rw [ee, mul_comm]
  have e : ee s - ee t =
      ee t * (Complex.exp (Complex.I * ((2 * Real.pi * (s - t) : ℝ) : ℂ)) - 1) := by
    rw [h1, h2]
    ring
  rw [e, norm_mul, norm_ee, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (s - t))).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]

private theorem Phase.abs_le {φ : P → ℝ} {G : P → P} (h : Phase φ G) {ξ : P} (hξ : ξ ∈ Q0) :
    |φ ξ| ≤ 2 := by
  have s := h.sub_grad hξ zero_mem_Q0 zero_mem_Q0
  have n := norm_sub_le_one hξ zero_mem_Q0
  have n0 := norm_nonneg (ξ - 0)
  rw [h.phi_zero, h.grad_zero, sub_self, norm_zero] at s
  simp only [Pi.zero_apply, zero_mul, add_zero, sub_zero, mul_zero, zero_add] at s n n0
  nlinarith

/-- The extension of a bounded density is Lipschitz. -/
private theorem Ext_lipschitz {φ : P → ℝ} {G : P → P} (h : Phase φ G) {f : P → ℂ} (hf : Adm f)
    (hf1 : ∀ ξ, ‖f ξ‖ ≤ 1) (x y : V) :
    ‖Ext volume (Su φ) f x - Ext volume (Su φ) f y‖ ≤ 32 * ‖x - y‖ := by
  have hSu := measurable_Su h.meas
  rw [Ext, Ext, ← integral_sub (integrable_mul_char hSu hf.integrable x)
    (integrable_mul_char hSu hf.integrable y)]
  have hpt : ∀ ξ, ‖f ξ * ee (dot x (Su φ ξ)) - f ξ * ee (dot y (Su φ ξ))‖ ≤
      Q0.indicator (fun _ ↦ 32 * ‖x - y‖) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ Q0
    · rw [indicator_of_mem hξ, ← mul_sub, norm_mul]
      have h1 := norm_ee_sub_le (dot x (Su φ ξ)) (dot y (Su φ ξ))
      have h2 : |dot x (Su φ ξ) - dot y (Su φ ξ)| ≤ 4 * ‖x - y‖ := by
        have e : dot x (Su φ ξ) - dot y (Su φ ξ) =
            (x - y) 0 * ξ 0 + (x - y) 1 * ξ 1 + (x - y) 2 * φ ξ := by
          simp [dot, Su, Fin.sum_univ_three]
          ring
        have c : ∀ i, |(x - y) i| ≤ ‖x - y‖ := fun i ↦ norm_le_pi_norm (x - y) i
        have a : ∀ i, |ξ i| ≤ 1 := fun i ↦ by
          rw [_root_.abs_le]
          constructor <;> linarith [(hξ i).1, (hξ i).2]
        rw [e]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        rw [abs_mul, abs_mul, abs_mul]
        have t0 := mul_le_mul (c 0) (a 0) (abs_nonneg _) (norm_nonneg _)
        have t1 := mul_le_mul (c 1) (a 1) (abs_nonneg _) (norm_nonneg _)
        have t2 := mul_le_mul (c 2) (h.abs_le hξ) (abs_nonneg _) (norm_nonneg _)
        linarith
      have h3 : 2 * Real.pi * |dot x (Su φ ξ) - dot y (Su φ ξ)| ≤ 32 * ‖x - y‖ := by
        calc _ ≤ 2 * 4 * (4 * ‖x - y‖) := by
              gcongr
              exact Real.pi_le_four
          _ = _ := by ring
      calc _ ≤ 1 * (32 * ‖x - y‖) :=
            mul_le_mul (hf1 ξ) (h1.trans h3) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [indicator_of_notMem hξ, hf.supp ξ hξ]
      simp
  have hi : Integrable (Q0.indicator fun _ : P ↦ 32 * ‖x - y‖) :=
    (integrable_indicator_iff measurableSet_Q0).2 (integrableOn_const (by simp [volume_Q0]))
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ hpt)).trans (le_of_eq ?_)
  rw [integral_indicator measurableSet_Q0]
  simp [Measure.real, volume_Q0]

/-- A half-open unit interval contains, near each of its points, an interval of given length. -/
private theorem exists_interval {k : ℤ} {t r : ℝ} (ht : ⌊t⌋ = k) (hr : 0 < r) (hr2 : r ≤ 1 / 2) :
    ∃ c, ∀ s ∈ Ioo c (c + r), ⌊s⌋ = k ∧ |s - t| ≤ r := by
  have h1 := Int.floor_le t
  have h2 := Int.lt_floor_add_one t
  rw [ht] at h1 h2
  by_cases h : t ≤ k + 1 / 2
  · refine ⟨t, fun s hs ↦ ⟨Int.floor_eq_iff.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩⟩
    rw [_root_.abs_le]
    constructor <;> linarith [hs.1, hs.2]
  · push Not at h
    refine ⟨t - r, fun s hs ↦ ⟨Int.floor_eq_iff.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩⟩
    rw [_root_.abs_le]
    constructor <;> linarith [hs.1, hs.2]

/-- A Lipschitz function which is large at a point of a cube has large mass on the cube. -/
private theorem mass_lower {F : V → ℂ} (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (hL : ∀ x y, ‖F x - F y‖ ≤ 32 * ‖x - y‖) {m : Fin 3 → ℤ} {x : V} (hx : x ∈ cube m) :
    ENNReal.ofReal ((‖F x‖ / 2) ^ (7 / 2 : ℝ) * (‖F x‖ / 64) ^ 3) ≤
      ∫⁻ z in cube m, ‖F z‖ₑ ^ (7 / 2 : ℝ) := by
  set s := ‖F x‖ with hs
  rcases (norm_nonneg (F x)).eq_or_lt with h0 | h0
  · rw [← hs] at h0
    rw [← h0]
    simp
  rw [← hs] at h0
  have hr : 0 < s / 64 := by positivity
  have hr2 : s / 64 ≤ 1 / 2 := by linarith [hF1 x]
  choose c hc using fun i ↦ exists_interval (hx i) hr hr2
  set B : Set V := Set.pi univ fun i ↦ Ioo (c i) (c i + s / 64) with hB
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hBv : volume B = ENNReal.ofReal ((s / 64) ^ 3) := by
    rw [hB, volume_pi_pi]
    simp [ENNReal.ofReal_pow hr.le]
  have hsub : B ⊆ cube m := fun z hz i ↦ (hc i (z i) (hz i (mem_univ i))).1
  have hpt : ∀ z ∈ B, ENNReal.ofReal ((s / 2) ^ (7 / 2 : ℝ)) ≤ ‖F z‖ₑ ^ (7 / 2 : ℝ) := by
    intro z hz
    have h1 : ‖x - z‖ ≤ s / 64 := (pi_norm_le_iff_of_nonneg hr.le).2 fun i ↦ by
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
      exact (hc i (z i) (hz i (mem_univ i))).2
    have h2 := hL x z
    have h3 := norm_sub_norm_le (F x) (F z)
    have h4 : s / 2 ≤ ‖F z‖ := by linarith
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) h4 (by norm_num))
  calc _ = ∫⁻ _ in B, ENNReal.ofReal ((s / 2) ^ (7 / 2 : ℝ)) := by
        rw [setLIntegral_const, hBv, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ z in B, ‖F z‖ₑ ^ (7 / 2 : ℝ) := setLIntegral_mono' hBm hpt
    _ ≤ _ := lintegral_mono_set hsub

/-- The gain in integrability on one cube. -/
private theorem cube_gain : ∃ C : ℝ≥0, ∀ (F : V → ℂ) (_ : ∀ x, ‖F x‖ ≤ 1)
    (_ : ∀ x y, ‖F x - F y‖ ≤ 32 * ‖x - y‖) (m : Fin 3 → ℤ),
    ∫⁻ x in cube m, ‖F x‖ₑ ^ (15 / 4 : ℝ) ≤
      C * (∫⁻ x in cube m, ‖F x‖ₑ ^ (7 / 2 : ℝ)) ^ (27 / 26 : ℝ) := by
  set c : ℝ := (1 / 2) ^ (7 / 2 : ℝ) * (1 / 64) ^ 3 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨((ENNReal.ofReal c)⁻¹ ^ (1 / 26 : ℝ)).toNNReal, fun F hF1 hL m ↦ ?_⟩
  have hct : (ENNReal.ofReal c)⁻¹ ^ (1 / 26 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.inv_ne_top.2 (by simpa using hc0))
  rw [ENNReal.coe_toNNReal hct]
  set a := ∫⁻ x in cube m, ‖F x‖ₑ ^ (7 / 2 : ℝ) with ha
  have ha1 : a ≤ 1 := by
    have hv : volume (cube m) ≤ 1 := by
      have : cube m ⊆ Set.pi univ fun i ↦ Ico (m i : ℝ) (m i + 1) := fun x hx i _ ↦
        Int.floor_eq_iff.1 (hx i)
      refine (measure_mono this).trans ?_
      rw [volume_pi_pi]
      simp
    calc a ≤ ∫⁻ _ in cube m, 1 := by
          refine lintegral_mono fun x ↦ ENNReal.rpow_le_one ?_ (by norm_num)
          rw [← ofReal_norm, ENNReal.ofReal_le_one]
          exact hF1 x
      _ ≤ 1 := by rwa [setLIntegral_const, one_mul]
  have hpt : ∀ x ∈ cube m, ‖F x‖ₑ ^ (15 / 4 : ℝ) ≤
      (ENNReal.ofReal c)⁻¹ ^ (1 / 26 : ℝ) * a ^ (1 / 26 : ℝ) * ‖F x‖ₑ ^ (7 / 2 : ℝ) := by
    intro x hx
    have h1 := mass_lower hF1 hL hx
    have h2 : (‖F x‖ / 2) ^ (7 / 2 : ℝ) * (‖F x‖ / 64) ^ 3 = c * ‖F x‖ ^ (13 / 2 : ℝ) := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div (‖F x‖) 64,
        Real.mul_rpow (norm_nonneg _) (by norm_num), mul_pow, hc]
      have : ‖F x‖ ^ (13 / 2 : ℝ) = ‖F x‖ ^ (7 / 2 : ℝ) * ‖F x‖ ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num)
          (by norm_num)]
        norm_num
      rw [this]
      ring
    rw [h2, ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by norm_num), ofReal_norm] at h1
    have h3 : ‖F x‖ₑ ^ (13 / 2 : ℝ) ≤ (ENNReal.ofReal c)⁻¹ * a := by
      rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hc0))
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h1
    have h4 := ENNReal.rpow_le_rpow h3 (by norm_num : (0 : ℝ) ≤ 1 / 26)
    rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h4
    have e1 : (15 / 4 : ℝ) = 13 / 2 * (1 / 26) + 7 / 2 := by norm_num
    rw [e1, ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    exact mul_le_mul_left h4 _
  refine (setLIntegral_mono' (measurableSet_cube m) hpt).trans ?_
  have hat : a ^ (1 / 26 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ha1.trans_lt ENNReal.one_lt_top).ne
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hct hat), ← ha, mul_assoc]
  refine le_of_eq ?_
  congr 1
  conv_lhs => rw [← ENNReal.rpow_one a, ← ENNReal.rpow_mul]
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

/-- Summation of a sequence with a weak type bound. -/
private theorem weak_sum {C : ℝ} (hC : 0 < C) : ∃ K : ℝ≥0, ∀ {ι : Type} (a : ι → ℝ≥0∞)
    (_ : ∀ m, a m ≤ 1)
    (_ : ∀ (A : Finset ι) (μ : ℝ), 0 < μ → (∀ m ∈ A, ENNReal.ofReal μ ≤ a m) →
      (A.card : ℝ) * μ ≤ C * (A.card : ℝ) ^ (1 / 30 : ℝ)),
    ∑' m, a m ^ (27 / 26 : ℝ) ≤ K := by
  -- the number of indices at level `2 ^ (-(i + 1))`
  set r : ℝ := (2 : ℝ) ^ (30 / 29 - 27 / 26 : ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set K : ℝ := (C * 2) ^ (30 / 29 : ℝ) with hK
  have hK0 : 0 < K := by positivity
  have hsum : Summable fun i : ℕ ↦ K * r ^ i := (summable_geometric_of_lt_one hr0.le hr1).mul_left K
  refine ⟨(∑' i : ℕ, K * r ^ i).toNNReal, fun a ha hcount ↦ ?_⟩
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun A ↦ ?_
  classical
  let lev : ℕ → Finset _ := fun i ↦ A.filter fun m ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1)) ≤ a m
  have hlev : ∀ i, ((lev i).card : ℝ) ≤ (C * 2 ^ (i + 1)) ^ (30 / 29 : ℝ) := by
    intro i
    have h1 := hcount (lev i) ((1 / 2 : ℝ) ^ (i + 1)) (by positivity)
      fun m hm ↦ (Finset.mem_filter.1 hm).2
    rcases (Nat.cast_nonneg (α := ℝ) (lev i).card).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    set N : ℝ := ((lev i).card : ℝ) with hN
    have h2 : N ^ (29 / 30 : ℝ) ≤ C * 2 ^ (i + 1) := by
      have e : N = N ^ (29 / 30 : ℝ) * N ^ (1 / 30 : ℝ) := by
        rw [← Real.rpow_add h0]
        norm_num
      have hp : 0 < N ^ (1 / 30 : ℝ) := Real.rpow_pos_of_pos h0 _
      have h3 : N ^ (29 / 30 : ℝ) * (1 / 2 : ℝ) ^ (i + 1) ≤ C := by
        refine le_of_mul_le_mul_right ?_ hp
        calc _ = N ^ (29 / 30 : ℝ) * N ^ (1 / 30 : ℝ) * (1 / 2 : ℝ) ^ (i + 1) := by ring
          _ = N * (1 / 2 : ℝ) ^ (i + 1) := by rw [← e]
          _ ≤ _ := h1
      have h4 : (1 / 2 : ℝ) ^ (i + 1) * 2 ^ (i + 1) = 1 := by
        rw [← mul_pow, one_div, inv_mul_cancel₀ two_ne_zero, one_pow]
      calc N ^ (29 / 30 : ℝ) = N ^ (29 / 30 : ℝ) * (1 / 2 : ℝ) ^ (i + 1) * 2 ^ (i + 1) := by
            rw [mul_assoc, h4, mul_one]
        _ ≤ _ := by gcongr
    have h5 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 30 / 29)
    rw [← Real.rpow_mul h0.le] at h5
    norm_num at h5
    norm_num
    exact h5
  have hpt : ∀ m ∈ A, a m ^ (27 / 26 : ℝ) ≤ ∑' i : ℕ,
      if m ∈ lev i then ENNReal.ofReal (((1 / 2 : ℝ) ^ i) ^ (27 / 26 : ℝ)) else 0 := by
    intro m hm
    by_cases h0 : a m = 0
    · rw [h0, ENNReal.zero_rpow_of_pos (by norm_num)]
      exact zero_le
    have hat : a m ≠ ⊤ := ((ha m).trans_lt ENNReal.one_lt_top).ne
    obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near_of_lt_one (x := (a m).toReal) (y := 1 / 2)
      (ENNReal.toReal_pos h0 hat)
      (ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top (ha m))
      (by norm_num) (by norm_num)
    refine le_trans ?_ (le_tsum _ i)
    have hmem : m ∈ lev i := by
      refine Finset.mem_filter.2 ⟨hm, ?_⟩
      rw [ENNReal.ofReal_le_iff_le_toReal hat]
      exact hi1.le
    rw [ite_eq_left hmem, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [← ENNReal.ofReal_toReal hat]
    exact ENNReal.ofReal_le_ofReal hi2
  calc ∑ m ∈ A, a m ^ (27 / 26 : ℝ) ≤ ∑ m ∈ A, ∑' i : ℕ,
        (if m ∈ lev i then ENNReal.ofReal (((1 / 2 : ℝ) ^ i) ^ (27 / 26 : ℝ)) else 0) :=
        Finset.sum_le_sum hpt
    _ = ∑' i : ℕ, ∑ m ∈ A,
        (if m ∈ lev i then ENNReal.ofReal (((1 / 2 : ℝ) ^ i) ^ (27 / 26 : ℝ)) else 0) :=
        (Summable.tsum_finsetSum fun m _ ↦ CompleteLattice.summable).symm
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (K * r ^ i) := by
        refine tsum_le_tsum fun i ↦ ?_
        rw [← Finset.sum_filter]
        have hf : A.filter (fun m ↦ m ∈ lev i) = lev i := by
          ext m
          simp [lev]
        rw [hf, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (mul_le_mul_of_nonneg_right (hlev i) (by positivity)).trans (le_of_eq ?_)
        have e1 : C * 2 ^ (i + 1) = C * 2 * 2 ^ i := by ring
        have e2 : ((1 / 2 : ℝ) ^ i) ^ (27 / 26 : ℝ) = ((2 : ℝ) ^ (-(27 / 26) : ℝ)) ^ i := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), one_div, Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num)]
          congr 1
          ring
        have e3 : ((2 : ℝ) ^ i) ^ (30 / 29 : ℝ) = ((2 : ℝ) ^ (30 / 29 : ℝ)) ^ i := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), mul_comm]
        rw [e1, Real.mul_rpow (by positivity) (by positivity), e2, e3, mul_assoc, ← mul_pow, hr,
          ← Real.rpow_add (by norm_num), ← sub_eq_add_neg]
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) hsum]
        rfl

/-! ### The spherical cap belongs to the class of phases -/

/-- The height of the rescaled cap. -/
private def capS (h : ℝ) (ξ : P) : ℝ := Real.sqrt (1 - h ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2))

private theorem capS_facts {ξ : P} (hξ : ξ ∈ Q0) : 9998 / 10000 ≤ capS (1 / 100) ξ ∧ capS (1 / 100)
    ξ ≤ 1 ∧
    capS (1 / 100) ξ ^ 2 = 1 - 1 / 10000 * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
  have h0 := coord_sq_le hξ 0
  have h1 := coord_sq_le hξ 1
  have e : (1 : ℝ) - (1 / 100) ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) =
      1 - 1 / 10000 * (ξ 0 ^ 2 + ξ 1 ^ 2) := by ring
  have hp : 0 ≤ (1 : ℝ) - (1 / 100) ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
    rw [e]
    linarith
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_one.2 ?_, ?_⟩
  · rw [e]
    norm_num
    linarith
  · rw [e]
    linarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
  · rw [capS, Real.sq_sqrt hp, e]

private theorem capS_diff {ξ η : P} (hξ : ξ ∈ Q0) (hη : η ∈ Q0) :
    |capS (1 / 100) ξ - capS (1 / 100) η| ≤ 21 / 100000 * ‖ξ - η‖ := by
  obtain ⟨a1, _, a3⟩ := capS_facts hξ
  obtain ⟨b1, _, b3⟩ := capS_facts hη
  set s := capS (1 / 100) ξ
  set t := capS (1 / 100) η
  have c0 := abs_coord_le (ξ - η) 0
  have c1 := abs_coord_le (ξ - η) 1
  rw [Pi.sub_apply] at c0 c1
  have e : (s - t) * (s + t) =
      -(1 / 10000) * ((ξ 0 - η 0) * (ξ 0 + η 0) + (ξ 1 - η 1) * (ξ 1 + η 1)) := by
    linear_combination a3 - b3
  have p : ∀ i, |ξ i + η i| ≤ 2 := fun i ↦ by
    have x := hξ i
    have y := hη i
    rw [abs_le]
    constructor <;> linarith
  have h1 : |(s - t) * (s + t)| ≤ 1 / 10000 * (4 * ‖ξ - η‖) := by
    rw [e, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10000)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
    rw [abs_mul, abs_mul]
    have q0 := mul_le_mul c0 (p 0) (abs_nonneg _) (norm_nonneg _)
    have q1 := mul_le_mul c1 (p 1) (abs_nonneg _) (norm_nonneg _)
    linarith
  rw [abs_mul, abs_of_pos (by linarith : 0 < s + t)] at h1
  have h2 : |s - t| * (19996 / 10000) ≤ |s - t| * (s + t) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith [norm_nonneg (ξ - η)]

/-- The rescaled spherical cap is a small perturbation of the paraboloid. -/
private theorem cap_phase : Phase (cφ (1 / 100)) (cG (1 / 100)) := by
  refine ⟨measurable_cφ _, by simp [cφ], ?_, fun ξ hξ η hη i ↦ ?_, fun ξ hξ η hη ↦ ?_⟩
  · ext i
    simp [cG]
  · obtain ⟨a1, a2, _⟩ := capS_facts hξ
    obtain ⟨b1, b2, _⟩ := capS_facts hη
    have hd := capS_diff hξ hη
    have eG : ∀ ζ : P, cG (1 / 100) ζ i = ζ i / capS (1 / 100) ζ := fun ζ ↦ rfl
    rw [eG, eG]
    set s := capS (1 / 100) ξ
    set t := capS (1 / 100) η
    have hs : 0 < s := by linarith
    have ht : 0 < t := by linarith
    have c := abs_coord_le (ξ - η) i
    rw [Pi.sub_apply] at c
    have hn := norm_nonneg (ξ - η)
    have hηi : |η i| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hη i).1, (hη i).2]
    have e : ξ i / s - η i / t - (ξ i - η i) =
        ((ξ i - η i) * ((1 - s) * t) + η i * (t - s)) / (s * t) := by
      field_simp
      ring
    rw [e, abs_div, abs_of_pos (mul_pos hs ht), div_le_iff₀ (mul_pos hs ht)]
    have h1 : |(ξ i - η i) * ((1 - s) * t)| ≤ ‖ξ - η‖ * (2 / 10000) := by
      rw [abs_mul]
      refine mul_le_mul c ?_ (abs_nonneg _) hn
      rw [abs_of_nonneg (mul_nonneg (by linarith) ht.le)]
      nlinarith
    have h2 : |η i * (t - s)| ≤ 21 / 100000 * ‖ξ - η‖ := by
      rw [abs_mul, abs_sub_comm t s]
      calc |η i| * |s - t| ≤ 1 * (21 / 100000 * ‖ξ - η‖) :=
            mul_le_mul hηi hd (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have h3 : 999 / 1000 ≤ s * t := by nlinarith
    refine (abs_add_le _ _).trans ?_
    have h4 : 1 / 1000 * ‖ξ - η‖ * (999 / 1000) ≤ 1 / 1000 * ‖ξ - η‖ * (s * t) := by gcongr
    linarith
  · obtain ⟨a1, a2, a3⟩ := capS_facts hξ
    obtain ⟨b1, b2, b3⟩ := capS_facts hη
    have hd := capS_diff hξ hη
    have eG : ∀ i, cG (1 / 100) η i = η i / capS (1 / 100) η := fun i ↦ rfl
    have ep : ∀ ζ : P, cφ (1 / 100) ζ = (1 - capS (1 / 100) ζ) * 10000 := fun ζ ↦ by
      rw [cφ, capS]
      ring
    rw [eG, eG, ep, ep]
    set s := capS (1 / 100) ξ
    set t := capS (1 / 100) η
    have ht : 0 < t := by linarith
    have c0 := abs_coord_le (ξ - η) 0
    have c1 := abs_coord_le (ξ - η) 1
    rw [Pi.sub_apply] at c0 c1
    have hn := norm_nonneg (ξ - η)
    set x := ξ 0 - η 0 with hx
    set y := ξ 1 - η 1 with hy
    have x2 : x ^ 2 ≤ ‖ξ - η‖ ^ 2 := by
      rw [← sq_abs]
      gcongr
    have y2 : y ^ 2 ≤ ‖ξ - η‖ ^ 2 := by
      rw [← sq_abs]
      gcongr
    have d2 : (s - t) ^ 2 ≤ (21 / 100000 * ‖ξ - η‖) ^ 2 := by
      rw [← sq_abs]
      gcongr
    have e : (1 - s) * 10000 - (1 - t) * 10000 - (η 0 / t * x + η 1 / t * y) -
        (x ^ 2 + y ^ 2) / 2 = ((x ^ 2 + y ^ 2) * (1 - t) + 10000 * (s - t) ^ 2) / (2 * t) := by
      have h1 : 10000 * s ^ 2 = 10000 - (ξ 0 ^ 2 + ξ 1 ^ 2) := by rw [a3]; ring
      have h2 : 10000 * t ^ 2 = 10000 - (η 0 ^ 2 + η 1 ^ 2) := by rw [b3]; ring
      rw [eq_div_iff (by positivity)]
      field_simp
      rw [hx, hy]
      linear_combination -h1 + h2
    rw [e, abs_of_nonneg (div_nonneg (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (s - t)])
      (by positivity)), div_le_iff₀ (by positivity)]
    have h5 : (x ^ 2 + y ^ 2) * (1 - t) ≤ (2 * ‖ξ - η‖ ^ 2) * (2 / 10000) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have h6 : 1 / 1000 * ‖ξ - η‖ ^ 2 * (2 * (9998 / 10000)) ≤
        1 / 1000 * ‖ξ - η‖ ^ 2 * (2 * t) := by gcongr
    nlinarith [sq_nonneg ‖ξ - η‖]

private theorem cap_decay : Decay (cφ (1 / 100)) := fun z _ hZ hz ↦
  kern_decay (by norm_num) le_rfl z hZ hz

/-- The global extension estimate for a small spherical cap at exponent `15 / 4`. -/
private theorem cap_global : ∃ C : ℝ≥0, ∀ f : P → ℂ, Adm f → (∀ ξ, ξ ∉ Q1 → f ξ = 0)
    → (∀ ξ, ‖f ξ‖ ≤ 1) →
    ∫⁻ x, ‖Ext volume (Su (cφ (1 / 100))) f x‖ₑ ^ (15 / 4 : ℝ) ≤ C := by
  obtain ⟨C1, hC1, h1⟩ := count_bound 60 (by norm_num)
  obtain ⟨K, h2⟩ := weak_sum hC1
  obtain ⟨C3, h3⟩ := cube_gain
  refine ⟨C3 * K, fun f hf hf1 hf2 ↦ ?_⟩
  set F := Ext volume (Su (cφ (1 / 100))) f with hF
  have hFb : ∀ x, ‖F x‖ ≤ 1 := norm_Ext_le_one hf hf2
  have hFL : ∀ x y, ‖F x - F y‖ ≤ 32 * ‖x - y‖ := Ext_lipschitz cap_phase hf hf2
  have ham : ∀ m, am (cφ (1 / 100)) f m ≤ 1 := by
    intro m
    have hv : volume (cube m) ≤ 1 := by
      have : cube m ⊆ Set.pi univ fun i ↦ Ico (m i : ℝ) (m i + 1) := fun x hx i _ ↦
        Int.floor_eq_iff.1 (hx i)
      refine (measure_mono this).trans ?_
      rw [volume_pi_pi]
      simp
    calc _ ≤ ∫⁻ _ in cube m, 1 := by
          refine lintegral_mono fun x ↦ ENNReal.rpow_le_one ?_ (by norm_num)
          rw [← ofReal_norm, ENNReal.ofReal_le_one]
          exact hFb x
      _ ≤ 1 := by rwa [setLIntegral_const, one_mul]
  have hsum := h2 (am (cφ (1 / 100)) f) ham fun A μ hμ hA ↦ by
    have := h1 _ _ cap_phase cap_decay f hf hf1 hf2 A μ hμ hA
    norm_num at this
    norm_num
    exact this
  have hsplit : ∫⁻ x, ‖F x‖ₑ ^ (15 / 4 : ℝ) = ∑' m, ∫⁻ x in cube m, ‖F x‖ₑ ^ (15 / 4 : ℝ) := by
    rw [← lintegral_iUnion (fun m ↦ measurableSet_cube m) (fun _ _ h ↦ cube_disjoint h),
      iUnion_cube, Measure.restrict_univ]
  rw [hsplit]
  refine (tsum_le_tsum fun m ↦ h3 F hFb hFL m).trans ?_
  rw [ENNReal.tsum_mul_left]
  push_cast
  exact mul_le_mul_right hsum _

/-! ### Parametrising a cap of the sphere -/

/-- The parametrisation of a cap near the north pole. -/
private def cp (ξ : P) : AmbientSpace :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![1 / 100 * ξ 0, 1 / 100 * ξ 1, 1 - (1 / 100) ^ 2 * cφ (1 / 100) ξ]

private theorem cp_zero (ξ : P) : cp ξ 0 = 1 / 100 * ξ 0 := rfl

private theorem cp_one (ξ : P) : cp ξ 1 = 1 / 100 * ξ 1 := rfl

private theorem cp_two (ξ : P) : cp ξ 2 = 1 - (1 / 100) ^ 2 * cφ (1 / 100) ξ := rfl

private theorem cp_two' (ξ : P) : cp ξ 2 = Real.sqrt (1 - (1 / 100) ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2)) := by
  rw [cp_two, cφ]
  ring

private theorem measurable_cp : Measurable cp := by
  have h := measurable_cφ (1 / 100)
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.2 fun i ↦ ?_)
  fin_cases i
  · exact (measurable_pi_apply 0).const_mul _
  · exact (measurable_pi_apply 1).const_mul _
  · exact measurable_const.sub (h.const_mul _)

/-- The open condition which defines the cap. -/
private def capU : Set AmbientSpace := {y | (1 / 400 < y 0 ∧ y 0 < 3 / 400) ∧
  (1 / 400 < y 1 ∧ y 1 < 3 / 400) ∧ 0 < y 2}

private theorem isOpen_capU : IsOpen capU := by
  have h : ∀ i : Fin 3, Continuous fun y : AmbientSpace ↦ y i := fun i ↦ by fun_prop
  exact ((isOpen_lt continuous_const (h 0)).and (isOpen_lt (h 0) continuous_const)).and
    (((isOpen_lt continuous_const (h 1)).and (isOpen_lt (h 1) continuous_const)).and
      (isOpen_lt continuous_const (h 2)))

private theorem sphere_coords {y : AmbientSpace} (hy : y ∈ unitSphere) :
    y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
  have hn : ‖y‖ = 1 := by simpa [unitSphere] using hy
  simpa [Fin.sum_univ_succ, hn, add_assoc] using (EuclideanSpace.real_norm_sq_eq y).symm

/-- The planar coordinates of a point of the cap. -/
private def pr (y : AmbientSpace) : P := ![100 * y 0, 100 * y 1]

private theorem cap_param {y : AmbientSpace} (hy : y ∈ unitSphere) (hU : y ∈ capU) :
    pr y ∈ Q1 ∧ cp (pr y) = y := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c⟩ := hU
  have hs := sphere_coords hy
  have p0 : pr y 0 = 100 * y 0 := rfl
  have p1 : pr y 1 = 100 * y 1 := rfl
  constructor
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [p0]
      constructor <;> linarith
    · rw [p1]
      constructor <;> linarith
  · ext i
    fin_cases i
    · change cp (pr y) 0 = y 0
      rw [cp_zero, p0]
      ring
    · change cp (pr y) 1 = y 1
      rw [cp_one, p1]
      ring
    · change cp (pr y) 2 = y 2
      rw [cp_two', p0, p1]
      have : 1 - (1 / 100 : ℝ) ^ 2 * ((100 * y 0) ^ 2 + (100 * y 1) ^ 2) = y 2 ^ 2 := by
        linear_combination -hs
      rw [this, Real.sqrt_sq c.le]

/-- The centre of the cap. -/
private def pole : AmbientSpace := cp fun _ ↦ 1 / 2

private theorem pole_mem : pole ∈ unitSphere ∧ pole ∈ capU := by
  have h0 : pole 0 = 1 / 200 := by rw [pole, cp_zero]; norm_num
  have h1 : pole 1 = 1 / 200 := by rw [pole, cp_one]; norm_num
  have h2 : pole 2 = Real.sqrt (19999 / 20000) := by
    rw [pole, cp_two']
    congr 1
    norm_num
  constructor
  · have hn : ‖pole‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h0, h1, h2,
        Real.sq_sqrt (by norm_num)]
      norm_num
    have : ‖pole‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hn
    simpa [unitSphere] using this
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [h0]; norm_num
    · rw [h0]; norm_num
    · rw [h1]; norm_num
    · rw [h1]; norm_num
    · rw [h2]
      exact Real.sqrt_pos.2 (by norm_num)

/-! ### Comparison of the surface measure with the parameter measure -/

private theorem cp_dist {ξ η : P} (hξ : ξ ∈ Q0) (hη : η ∈ Q0) : dist (cp ξ) (cp η) ≤ dist ξ η := by
  have h2 : |cp ξ 2 - cp η 2| ≤ 1 / 100 * ‖ξ - η‖ := by
    rw [cp_two', cp_two']
    have a := coord_sq_le hξ 0
    have b := coord_sq_le hξ 1
    have c := coord_sq_le hη 0
    have d := coord_sq_le hη 1
    set s := Real.sqrt (1 - (1 / 100) ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2)) with hs
    set t := Real.sqrt (1 - (1 / 100) ^ 2 * (η 0 ^ 2 + η 1 ^ 2)) with ht
    have ss : s ^ 2 = 1 - (1 / 100) ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) := Real.sq_sqrt (by linarith)
    have tt : t ^ 2 = 1 - (1 / 100) ^ 2 * (η 0 ^ 2 + η 1 ^ 2) := Real.sq_sqrt (by linarith)
    have s1 : 1 / 2 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
    have t1 : 1 / 2 ≤ t := Real.le_sqrt_of_sq_le (by linarith)
    have e : (s - t) * (s + t) = -((1 / 100) ^ 2 * ((ξ 0 - η 0) * (ξ 0 + η 0) +
        (ξ 1 - η 1) * (ξ 1 + η 1))) := by linear_combination ss - tt
    have q : ∀ i, |(ξ i - η i) * (ξ i + η i)| ≤ ‖ξ - η‖ * 2 := fun i ↦ by
      rw [abs_mul]
      refine mul_le_mul (norm_le_pi_norm (ξ - η) i) ?_ (abs_nonneg _) (norm_nonneg _)
      rw [abs_le]
      constructor <;> linarith [(hξ i).1, (hξ i).2, (hη i).1, (hη i).2]
    have h1 : |(s - t) * (s + t)| ≤ (1 / 100) ^ 2 * (4 * ‖ξ - η‖) := by
      rw [e, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 100) ^ 2)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
      linarith [q 0, q 1]
    rw [abs_mul, abs_of_pos (by linarith : 0 < s + t)] at h1
    have h3 : |s - t| * 1 ≤ |s - t| * (s + t) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith [norm_nonneg (ξ - η)]
  have hn := norm_nonneg (ξ - η)
  rw [dist_eq_norm ξ η, EuclideanSpace.dist_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_iff.2 ⟨hn, ?_⟩
  simp only [Real.dist_eq]
  have h0 : |cp ξ 0 - cp η 0| ≤ 1 / 100 * ‖ξ - η‖ := by
    rw [cp_zero, cp_zero, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (ξ - η) 0) (by norm_num)
  have h1 : |cp ξ 1 - cp η 1| ≤ 1 / 100 * ‖ξ - η‖ := by
    rw [cp_one, cp_one, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (ξ - η) 1) (by norm_num)
  have k0 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have k1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have k2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith [sq_nonneg ‖ξ - η‖]

/-- The measure on the sphere obtained from the parameter square. -/
private def ν : Measure AmbientSpace := Measure.map cp (volume.restrict Q1)

private theorem measurableSet_Q1 : MeasurableSet Q1 := by
  have : Q1 = Set.pi univ fun _ ↦ Ico (1 / 4 : ℝ) (3 / 4) := by
    ext ξ
    simp [Q1]
  rw [this]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private instance : IsFiniteMeasure ν := by
  have h1 : volume Q1 ≤ 1 := (measure_mono Q1_subset).trans volume_Q0.le
  have : IsFiniteMeasure (volume.restrict Q1) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h1.trans_lt ENNReal.one_lt_top⟩
  exact Measure.isFiniteMeasure_map _ _

private theorem surface_le : ∃ c : ℝ≥0, surfaceMeasure.restrict capU ≤ c • ν := by
  have hdef := Measure.euclideanHausdorffMeasure_def (X := AmbientSpace) 2
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (Measure.euclideanHausdorffMeasure 2 : Measure AmbientSpace) =
      c • Measure.hausdorffMeasure ((2 : ℕ) : ℝ) := ⟨_, hdef⟩
  refine ⟨c, Measure.le_iff.2 fun B hB ↦ ?_⟩
  have hS : MeasurableSet unitSphere := Metric.isClosed_sphere.measurableSet
  rw [Measure.restrict_apply hB, surfaceMeasure,
    Measure.restrict_apply (hB.inter isOpen_capU.measurableSet), hc, smul_apply,
    smul_apply, ν, Measure.map_apply measurable_cp hB,
    Measure.restrict_apply (measurable_cp hB)]
  rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_right ?_ _
  have hsub : B ∩ capU ∩ unitSphere ⊆ cp '' (cp ⁻¹' B ∩ Q1) := by
    rintro y ⟨⟨hyB, hyU⟩, hyS⟩
    obtain ⟨h1, h2⟩ := cap_param hyS hyU
    exact ⟨pr y, ⟨by rw [mem_preimage, h2]; exact hyB, h1⟩, h2⟩
  have hlip : LipschitzOnWith 1 cp (cp ⁻¹' B ∩ Q1) := LipschitzOnWith.of_dist_le_mul
    fun ξ hξ η hη ↦ by
      rw [NNReal.coe_one, one_mul]
      exact cp_dist (Q1_subset hξ.2) (Q1_subset hη.2)
  refine (measure_mono hsub).trans ((hlip.hausdorffMeasure_image_le (by norm_num)).trans ?_)
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul]
  have hvol := hausdorffMeasure_pi_real (ι := Fin 2)
  rw [Fintype.card_fin] at hvol
  rw [hvol]

/-- Integration over the cap in terms of the parameters. -/
private theorem cap_integral : ∃ (c : ℝ≥0) (J : AmbientSpace → ℝ), Measurable J ∧ (∀ y, 0 ≤ J y) ∧
    (∀ y, J y ≤ c) ∧ ∀ g : AmbientSpace → ℂ, Measurable g →
      ∫ y in capU, g y ∂surfaceMeasure = ∫ ξ in Q1, (J (cp ξ) : ℂ) * g (cp ξ) := by
  obtain ⟨c, hc⟩ := surface_le
  set μ := surfaceMeasure.restrict capU with hμ
  have hcfin : IsFiniteMeasure (c • ν) := inferInstance
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hc
  have hac : μ ≪ ν := (Measure.absolutelyContinuous_of_le hc).trans
    (Measure.smul_absolutelyContinuous)
  set j := μ.rnDeriv ν with hj
  have mj : Measurable j := Measure.measurable_rnDeriv _ _
  have := Measure.haveLebesgueDecomposition_of_sigmaFinite μ ν
  have hwd : ν.withDensity j = μ := Measure.withDensity_rnDeriv_eq _ _ hac
  have hjc : ∀ᵐ y ∂ν, j y ≤ c := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite mj fun s hs _ ↦ ?_
    rw [← withDensity_apply _ hs, hwd, setLIntegral_const]
    have := Measure.le_iff.1 hc s hs
    rwa [smul_apply, ENNReal.smul_def, smul_eq_mul] at this
  refine ⟨c, fun y ↦ min (j y).toReal c, mj.ennreal_toReal.min measurable_const,
    fun y ↦ le_min ENNReal.toReal_nonneg c.coe_nonneg, fun y ↦ min_le_right _ _, fun g hg ↦ ?_⟩
  have e1 : ∫ y, g y ∂μ = ∫ y, ((min (j y).toReal c : ℝ) : ℂ) * g y ∂ν := by
    rw [← hwd, integral_withDensity_eq_integral_toReal_smul mj
      (hjc.mono fun y hy ↦ hy.trans_lt ENNReal.coe_lt_top)]
    refine integral_congr_ae (hjc.mono fun y hy ↦ ?_)
    have : min (j y).toReal c = (j y).toReal := min_eq_left (by
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hy)
    simp only [this]
    rw [Complex.real_smul]
  rw [e1, ν, integral_map measurable_cp.aemeasurable]
  exact ((Complex.measurable_ofReal.comp
    (mj.ennreal_toReal.min measurable_const)).mul hg).aestronglyMeasurable

/-! ### Transfer to the sphere -/

private theorem extension_eq (g : AmbientSpace → ℂ) (x : AmbientSpace) :
    extension g x = ∫ y, ee (-(inner ℝ y x)) * g y ∂surfaceMeasure := by
  rw [extension, VectorFourier.fourierIntegral]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [innerₗ_apply_apply, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, ee]

private theorem surface_finite : IsFiniteMeasure surfaceMeasure := by
  obtain ⟨_, _, h⟩ := upperBoundInfinity_holds
  have h1 := (h (fun _ ↦ (1 : ℂ)) (memLp_top_const 1)).1 0
  have h2 : Integrable (fun _ : AmbientSpace ↦ (1 : ℂ)) surfaceMeasure := by simpa using h1
  simpa using integrable_const_iff.1 h2

/-- The linear change of variables between space and the parameters of the cap. -/
private def cM : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(1 / 100), 0, 0; 0, -(1 / 100), 0; 0, 0, (1 / 100) ^ 2]

private theorem det_cM : cM.det = (1 / 100) ^ 4 := by
  rw [cM, Matrix.det_fin_three]
  simp
  norm_num

private theorem inner_cp (ξ : P) (x : AmbientSpace) : -(inner ℝ (cp ξ) x) =
    -(x 2) + dot (cM.mulVec x.ofLp) (Su (cφ (1 / 100)) ξ) := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, cp_zero, cp_one, cp_two]
  simp [dot, cM, Su, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The extension estimate for densities supported in the cap. -/
private theorem cap_estimate : ∃ K : ℝ≥0, ∀ g : AmbientSpace → ℂ, Measurable g → (∀ y, ‖g y‖ ≤ 1) →
    (∀ y, y ∉ capU → g y = 0) → ∫⁻ x, ‖extension g x‖ₑ ^ (15 / 4 : ℝ) ≤ K := by
  obtain ⟨C, hC⟩ := cap_global
  obtain ⟨c, J, mJ, hJ0, hJc, hint⟩ := cap_integral
  set b : ℝ := c + 1 with hb
  have hb0 : 0 < b := by positivity
  set d : ℝ≥0∞ := ENNReal.ofReal |cM.det| with hd
  have hdet : cM.det ≠ 0 := by
    rw [det_cM]
    norm_num
  have hd0 : d ≠ 0 := by simpa [hd] using hdet
  refine ⟨(ENNReal.ofReal b ^ (15 / 4 : ℝ) * (d⁻¹ * C)).toNNReal, fun g mg hg1 hg0 ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (by finiteness)]
  set f : P → ℂ := Q1.indicator fun ξ ↦ ((J (cp ξ) / b : ℝ) : ℂ) * g (cp ξ) with hf
  have mf : Measurable f := ((Complex.measurable_ofReal.comp
    ((mJ.comp measurable_cp).div_const b)).mul (mg.comp measurable_cp)).indicator measurableSet_Q1
  have hf1 : ∀ ξ, ξ ∉ Q1 → f ξ = 0 := fun ξ hξ ↦ indicator_of_notMem hξ _
  have hf2 : ∀ ξ, ‖f ξ‖ ≤ 1 := by
    intro ξ
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hJ0 _) hb0.le)]
    have h1 : J (cp ξ) / b ≤ 1 := (div_le_one hb0).2 (by linarith [hJc (cp ξ)])
    calc _ ≤ 1 * (1 : ℝ) := mul_le_mul h1 (hg1 _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hfA : Adm f := ⟨mf, ⟨1, hf2⟩, fun ξ hξ ↦ hf1 ξ fun h ↦ hξ (Q1_subset h)⟩
  set F := Ext volume (Su (cφ (1 / 100))) f with hF
  have mF : Measurable F := measurable_Ext_adm (measurable_cφ _) hfA
  have key : ∀ x : AmbientSpace, ‖extension g x‖ₑ = ENNReal.ofReal b * ‖F (cM.mulVec x.ofLp)‖ₑ := by
    intro x
    have mG : Measurable fun y : AmbientSpace ↦ ee (-(inner ℝ y x)) * g y := by
      have h1 : Continuous fun y : AmbientSpace ↦ -(inner ℝ y x) := by fun_prop
      exact (continuous_ee.measurable.comp h1.measurable).mul mg
    have e1 : extension g x =
        ∫ ξ in Q1, (J (cp ξ) : ℂ) * (ee (-(inner ℝ (cp ξ) x)) * g (cp ξ)) := by
      rw [extension_eq, ← hint _ mG]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [hg0 y hy, mul_zero]).symm
    have e2 : extension g x = (b : ℂ) * (ee (-(x 2)) * F (cM.mulVec x.ofLp)) := by
      rw [e1, hF, Ext, ← integral_const_mul, ← integral_const_mul,
        ← integral_indicator measurableSet_Q1]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      by_cases hξ : ξ ∈ Q1
      · simp only [indicator_of_mem hξ, hf]
        rw [inner_cp, ee_add]
        push_cast
        have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
        field_simp
      · simp only [indicator_of_notMem hξ, hf]
        simp
    rw [e2, eNorm_mul, eNorm_mul, enorm_ee, one_mul, ← ofReal_norm (b : ℂ), Complex.norm_real,
      Real.norm_of_nonneg hb0.le]
  have mH : Measurable fun v : V ↦ ‖F v‖ₑ ^ (15 / 4 : ℝ) := by fun_prop
  have mM : Measurable fun v : V ↦ cM.mulVec v :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hvp := PiLp.volume_preserving_ofLp (Fin 3)
  calc ∫⁻ x, ‖extension g x‖ₑ ^ (15 / 4 : ℝ)
      = ENNReal.ofReal b ^ (15 / 4 : ℝ) *
          ∫⁻ x : AmbientSpace, ‖F (cM.mulVec x.ofLp)‖ₑ ^ (15 / 4 : ℝ) := by
        simp only [key, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 15 / 4)]
        rw [lintegral_const_mul' _ _ (by finiteness)]
    _ = ENNReal.ofReal b ^ (15 / 4 : ℝ) * ∫⁻ v : V, ‖F (cM.mulVec v)‖ₑ ^ (15 / 4 : ℝ) := by
        congr 1
        exact hvp.lintegral_comp (f := fun v : V ↦ ‖F (cM.mulVec v)‖ₑ ^ (15 / 4 : ℝ)) (mH.comp mM)
    _ = ENNReal.ofReal b ^ (15 / 4 : ℝ) * (d⁻¹ * ∫⁻ v : V, ‖F v‖ₑ ^ (15 / 4 : ℝ)) := by
        rw [lintegral_matrix cM hdet mH, ← hd, ← mul_assoc d⁻¹,
          ENNReal.inv_mul_cancel hd0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := by
        gcongr
        exact hC f hfA hf1 hf2

/-! ### Rotations -/

private theorem surface_preserving (A : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) :
    MeasurePreserving A surfaceMeasure surfaceMeasure := by
  have h := A.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure 2
  have hS : MeasurableSet unitSphere := Metric.isClosed_sphere.measurableSet
  have e : A.toIsometryEquiv ⁻¹' unitSphere = unitSphere := by
    ext x
    simp [unitSphere]
  have h2 := h.restrict_preimage hS
  rw [e] at h2
  exact h2

private theorem extension_rotate (A : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) (g : AmbientSpace → ℂ)
    (x : AmbientSpace) : extension g x = extension (fun z ↦ g (A.symm z)) (A x) := by
  rw [extension_eq, extension_eq]
  refine Eq.trans ?_ ((surface_preserving A).integral_comp A.toHomeomorph.measurableEmbedding
    fun z ↦ ee (-(inner ℝ z (A x))) * g (A.symm z))
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp

/-- Every point of the sphere is carried to the centre of the cap by a linear isometry. -/
private theorem exists_rotation {y : AmbientSpace} (hy : y ∈ unitSphere) :
    ∃ A : AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace, A y = pole := by
  have h1 : ‖y‖ = 1 := by simpa [unitSphere] using hy
  have h2 : ‖pole‖ = 1 := by simpa [unitSphere] using pole_mem.1
  exact ⟨(ℝ ∙ (y - pole))ᗮ.reflection, Submodule.reflection_sub (h1.trans h2.symm)⟩

/-- The exponent used for the final estimate. -/
private def pE : ℝ≥0∞ := 15 / 4

private theorem pE_real : pE = ENNReal.ofReal (15 / 4) := by
  rw [pE, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

private theorem eLpNorm_pE {F : AmbientSpace → ℂ} (hF : AEStronglyMeasurable F volume) :
    eLpNorm F pE volume = (∫⁻ x, ‖F x‖ₑ ^ (15 / 4 : ℝ)) ^ (4 / 15 : ℝ) := by
  have h : pE.toReal = 15 / 4 := by rw [pE_real, ENNReal.toReal_ofReal (by norm_num)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by rw [pE_real]; norm_num)
    (by rw [pE_real]; exact ENNReal.ofReal_ne_top) hF, h]
  norm_num

private theorem continuous_extension {g : AmbientSpace → ℂ} (hg : Integrable g surfaceMeasure) :
    Continuous (extension g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg

/-- The estimate for densities supported in finitely many rotated caps. -/
private theorem finite_caps (t : Finset (AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace)) : ∃ K : ℝ≥0,
    ∀ g : AmbientSpace → ℂ, Measurable g → (∀ y, ‖g y‖ ≤ 1) →
      (∀ y, (∀ A ∈ t, A y ∉ capU) → g y = 0) → eLpNorm (extension g) pE volume ≤ K := by
  have := surface_finite
  classical
  obtain ⟨K0, hK0⟩ := cap_estimate
  have hint : ∀ g : AmbientSpace → ℂ, Measurable g → (∀ y, ‖g y‖ ≤ 1) →
      Integrable g surfaceMeasure := fun g mg hg ↦
    Integrable.of_bound mg.aestronglyMeasurable 1 (ae_of_all _ hg)
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0, fun g _ _ hg0 ↦ ?_⟩
    have h0 : g = 0 := funext fun y ↦ hg0 y (by simp)
    have : extension g = 0 := funext fun x ↦ by rw [extension_eq, h0]; simp
    rw [this, eLpNorm_zero]
    exact zero_le
  | insert A t _ ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨K0 ^ (4 / 15 : ℝ) + K, fun g mg hg1 hg0 ↦ ?_⟩
    set W : Set AmbientSpace := A ⁻¹' capU with hW
    have mW : MeasurableSet W := A.continuous.measurable isOpen_capU.measurableSet
    set g1 := W.indicator g with hg1d
    set g2 := Wᶜ.indicator g with hg2d
    have m1 : Measurable g1 := mg.indicator mW
    have m2 : Measurable g2 := mg.indicator mW.compl
    have b1 : ∀ y, ‖g1 y‖ ≤ 1 := fun y ↦ (norm_indicator_le_norm_self _ _).trans (hg1 y)
    have b2 : ∀ y, ‖g2 y‖ ≤ 1 := fun y ↦ (norm_indicator_le_norm_self _ _).trans (hg1 y)
    have hsum : extension g = extension g1 + extension g2 := by
      funext x
      have i1 : Integrable (fun y ↦ ee (-(inner ℝ y x)) * g1 y) surfaceMeasure := by
        have hc : Continuous fun y : AmbientSpace ↦ ee (-(inner ℝ y x)) := by fun_prop
        exact (hint g1 m1 b1).bdd_mul (c := 1) hc.aestronglyMeasurable
          (ae_of_all _ fun _ ↦ (norm_ee _).le)
      have i2 : Integrable (fun y ↦ ee (-(inner ℝ y x)) * g2 y) surfaceMeasure := by
        have hc : Continuous fun y : AmbientSpace ↦ ee (-(inner ℝ y x)) := by fun_prop
        exact (hint g2 m2 b2).bdd_mul (c := 1) hc.aestronglyMeasurable
          (ae_of_all _ fun _ ↦ (norm_ee _).le)
      rw [Pi.add_apply, extension_eq, extension_eq, extension_eq, ← integral_add i1 i2]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only
      rw [← mul_add]
      congr 1
      by_cases h : y ∈ W
      · simp [hg1d, hg2d, h]
      · simp [hg1d, hg2d, h]
    have e1 : eLpNorm (extension g1) pE volume ≤ (K0 ^ (4 / 15 : ℝ) : ℝ≥0) := by
      rw [eLpNorm_pE (continuous_extension (hint g1 m1 b1)).aestronglyMeasurable,
        ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      have h1 := hK0 (fun z ↦ g1 (A.symm z)) (m1.comp A.symm.continuous.measurable)
        (fun y ↦ b1 _) fun y hy ↦ by
          refine indicator_of_notMem ?_ _
          simpa [hW] using hy
      refine le_trans (le_of_eq ?_) h1
      have mE : Measurable fun x ↦ ‖extension (fun z ↦ g1 (A.symm z)) x‖ₑ ^ (15 / 4 : ℝ) :=
        ((continuous_extension (hint _ (m1.comp A.symm.continuous.measurable)
          fun y ↦ b1 _)).measurable.eNorm).pow_const _
      rw [← A.measurePreserving.lintegral_comp mE]
      exact lintegral_congr fun x ↦ by rw [extension_rotate A g1 x]
    have e2 : eLpNorm (extension g2) pE volume ≤ K := by
      refine hK g2 m2 b2 fun y hy ↦ ?_
      by_cases h : y ∈ W
      · simp [hg2d, h]
      · rw [hg2d, indicator_of_mem h]
        refine hg0 y fun B hB ↦ ?_
        rcases Finset.mem_insert.1 hB with rfl | hB
        · exact h
        · exact hy B hB
    rw [hsum]
    refine (eLpNorm_add_le ?_).trans ?_
    · rw [pE_real]
      norm_num
    · push_cast
      exact add_le_add e1 e2

/-- The estimate for all bounded densities on the sphere. -/
private theorem sphere_estimate : ∃ K : ℝ≥0, ∀ g : AmbientSpace → ℂ, Measurable g → (∀ y, ‖g y‖ ≤ 1)
    →
    (∀ y, y ∉ unitSphere → g y = 0) → eLpNorm (extension g) pE volume ≤ K := by
  classical
  have hcpt : IsCompact unitSphere := isCompact_sphere 0 1
  let A : AmbientSpace → (AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace) := fun y ↦
    if h : y ∈ unitSphere then (exists_rotation h).choose else LinearIsometryEquiv.refl ℝ _
  have hA : ∀ y ∈ unitSphere, A y y = pole := fun y hy ↦ by
    simp only [A, hy, dite_true]
    exact (exists_rotation hy).choose_spec
  obtain ⟨s, hs, hcov⟩ := hcpt.elim_nhds_subcover (fun y ↦ A y ⁻¹' capU) fun y hy ↦
    (isOpen_capU.preimage (A y).continuous).mem_nhds (by
      rw [mem_preimage, hA y hy]
      exact pole_mem.2)
  obtain ⟨K, hK⟩ := finite_caps (s.image A)
  refine ⟨K, fun g mg hg1 hg0 ↦ hK g mg hg1 fun y hy ↦ hg0 y fun hyS ↦ ?_⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov hyS)
  exact hy (A z) (Finset.mem_image_of_mem A hz) hyz

/-- The extension estimate for the unit sphere at exponent `15 / 4`. -/
private theorem extensionEstimate_pE : ExtensionEstimate pE := by
  have hfin := surface_finite
  obtain ⟨K, hK⟩ := sphere_estimate
  obtain ⟨_, _, hinf⟩ := upperBoundInfinity_holds
  refine ⟨K, ENNReal.coe_lt_top, fun f hf ↦ ⟨(hinf f hf).1, ?_⟩⟩
  have hS : MeasurableSet unitSphere := Metric.isClosed_sphere.measurableSet
  set N : ℝ := (eLpNorm f ⊤ surfaceMeasure).toReal with hN
  have hNt : eLpNorm f ⊤ surfaceMeasure ≠ ⊤ := hf.eLpNorm_lt_top.ne
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hfm := hf.aestronglyMeasurable
  set f' := hfm.mk f with hf'
  have mf' : Measurable f' := hfm.stronglyMeasurable_mk.measurable
  have hae : f =ᵐ[surfaceMeasure] f' := hfm.ae_eq_mk
  have hbd : ∀ᵐ y ∂surfaceMeasure, ‖f' y‖ ≤ N := by
    have h1 : ∀ᵐ y ∂surfaceMeasure, ‖f y‖ₑ ≤ eLpNorm f ⊤ surfaceMeasure := by
      rw [eLpNorm_exponent_top hfm]
      exact ae_le_eLpNormEssSup
    filter_upwards [h1, hae] with y hy he
    rw [← he, hN, ← ENNReal.ofReal_le_iff_le_toReal hNt, ofReal_norm]
    exact hy
  have hsup : ∀ᵐ y ∂surfaceMeasure, y ∈ unitSphere := by
    rw [surfaceMeasure]
    exact ae_restrict_mem hS
  rcases hN0.eq_or_lt with h0 | h0
  · have hz : extension f = 0 := by
      funext x
      rw [extension_eq]
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hbd, hae] with y hy he
      rw [← h0] at hy
      rw [he, norm_le_zero_iff.1 hy, mul_zero]
    rw [hz, eLpNorm_zero]
    exact zero_le
  set T : Set AmbientSpace := unitSphere ∩ {y | ‖f' y‖ ≤ N} with hT
  have mT : MeasurableSet T := hS.inter (measurableSet_le mf'.norm measurable_const)
  set g : AmbientSpace → ℂ := T.indicator fun y ↦ (N : ℂ)⁻¹ * f' y with hg
  have mg : Measurable g := (mf'.const_mul _).indicator mT
  have hg1 : ∀ y, ‖g y‖ ≤ 1 := by
    intro y
    by_cases hy : y ∈ T
    · rw [hg, indicator_of_mem hy, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hN0, inv_mul_le_one₀ h0]
      exact hy.2
    · rw [hg, indicator_of_notMem hy, norm_zero]
      exact zero_le_one
  have hg0 : ∀ y, y ∉ unitSphere → g y = 0 := fun y hy ↦
    indicator_of_notMem (s := T) (fun h ↦ hy h.1) _
  have hscale : extension f = (N : ℂ) • extension g := by
    funext x
    rw [Pi.smul_apply, extension_eq, extension_eq, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hbd, hae, hsup] with y hy he hs
    have hyT : y ∈ T := ⟨hs, hy⟩
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    rw [he, hg, indicator_of_mem hyT]
    field_simp
  rw [hscale, eLpNorm_const_smul, ← ofReal_norm (N : ℂ), Complex.norm_real,
    Real.norm_of_nonneg hN0, hN, ENNReal.ofReal_toReal hNt, mul_comm]
  exact mul_le_mul_left (hK g mg hg1 hg0) _

/--
The statement that Tao--Vargas--Vega's row holds: `C₄₆ ≤ 4 - 2/9`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `4 - 2/9`: T. Tao, A. Vargas and L. Vega, A bilinear approach to the restriction and
Kakeya conjectures, J. Amer. Math. Soc. 11 (1998), no. 4, 967–1000.
-/
public theorem upperBoundFourSubTwoNinths_holds : upperBoundFourSubTwoNinths := by
  have h1 : FiniteAdmissibleExponent pE := by
    refine ⟨?_, ?_, extensionEstimate_pE⟩
    · rw [pE_real]
      exact ENNReal.ofReal_ne_top
    · rw [pE_real]
      norm_num
  refine (sInf_le h1).trans ?_
  have h2 : (4 : ENNReal) - 2 / 9 = ENNReal.ofReal (4 - 2 / 9) := by
    rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [h2, pE_real]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end MathlibExt.Analysis.SphereRestrictionExponentWanted
