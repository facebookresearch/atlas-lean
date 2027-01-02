/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteFamilySums
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Characteristic function estimate for signed dependent Bernoulli sums

Let `m` measurable Bernoulli indicators have common mean `p` and satisfy `ConditionalSign`.
Suppose `σ > 0`, `σ² = m p (1 - p)`, and the sum of ordered off-diagonal covariances is at most
`σ² ε`, with `ε ≥ 0`. For `|t| ≤ σ / 2`, the characteristic function `φ` of the centered sum
divided by `σ` satisfies `‖exp(t²/2) φ(t) - 1‖ ≤ exp(t²/2) (4t²/σ + 2|t|ε) |t|`.
-/

noncomputable section

open MeasureTheory Filter Complex

namespace ProbabilityTheory.FiniteFamily

-- Work with the original other-sum (not a rescaled conditioning σ-algebra).
private theorem cond_sign_test {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ]
    {Z R : Ω → ℝ} (hr : Measurable R) (hp : Integrable (fun u => Z u * R u) μ)
    (hs : ∀ᵐ u ∂μ, 0 ≤ (μ[fun v => Z v * R v | MeasurableSpace.comap R (borel ℝ)]) u)
    (f : ℝ → ℂ) (hf : Measurable f) (hzero : f 0 = 0) (C : ℝ)
    (hb : ∀ x, ‖f x‖ ≤ C * |x|) :
    ‖∫ u, Z u • f (R u) ∂μ‖ ≤ C * ∫ u, Z u * R u ∂μ := by
  let m := MeasurableSpace.comap R (borel ℝ)
  have hm : m ≤ mΩ := hr.comap_le
  let P := fun u => Z u * R u
  let d := fun x : ℝ => x⁻¹ • f x
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 1)
  have hd (x : ℝ) : ‖d x‖ ≤ C := by
    by_cases hx : x = 0
    · simpa [d, hx] using C0
    · change ‖x⁻¹ • f x‖ ≤ C
      rw [norm_smul, Real.norm_eq_abs, abs_inv, ← div_eq_inv_mul]
      exact (div_le_iff₀ (abs_pos.mpr hx)).mpr (hb x)
  have hdmeas : Measurable d := measurable_id.inv.smul hf
  have dd : Measurable[m] (d ∘ R) := hdmeas.comp (Measurable.of_comap_le le_rfl)
  have hprod : Integrable (P • (d ∘ R)) μ :=
    hp.smul_bdd C (hdmeas.comp hr).aestronglyMeasurable (ae_of_all _ fun u => hd (R u))
  have pull := condExp_smul_of_aestronglyMeasurable_right
    (f := P) (m := m) hp hprod dd.aestronglyMeasurable
  have eqn (u) : Z u • f (R u) = (P • (d ∘ R)) u := by
    by_cases h : R u = 0 <;> simp [P, d, h, hzero, mul_assoc]
  have eqInt : (∫ u, Z u • f (R u) ∂μ) = ∫ u, μ[P | m] u • d (R u) ∂μ := calc
    _ = ∫ u, (P • (d ∘ R)) u ∂μ := integral_congr_ae (ae_of_all _ eqn)
    _ = _ := (integral_condExp (μ := μ) (f := P • (d ∘ R)) hm).symm.trans (integral_congr_ae pull)
  rw [eqInt]
  calc _ ≤ ∫ u, (μ[P | m] u) * C ∂μ := by
          apply norm_integral_le_of_norm_le
            ((integrable_condExp (μ := μ) (f := P) (m := m)).mul_const C)
          filter_upwards [hs] with u hu
          change ‖μ[P | m] u • d (R u)‖ ≤ _
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]
          exact mul_le_mul_of_nonneg_left (hd _) hu
       _ = _ := by rw [integral_mul_const, integral_condExp hm, mul_comm]

private theorem cond_sign_char {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z R : Ω → ℝ} (hZ : Integrable Z μ) (hmean : ∫ u, Z u ∂μ = 0)
    (hr : Measurable R) (hp : Integrable (fun u => Z u * R u) μ)
    (hs : ∀ᵐ u ∂μ, 0 ≤ (μ[fun v => Z v * R v | MeasurableSpace.comap R (borel ℝ)]) u) (a : ℝ) :
    ‖∫ u, Z u • Complex.exp (Complex.I * (a * R u : ℝ)) ∂μ‖ ≤ |a| * ∫ u, Z u * R u ∂μ := by
  let e (x : ℝ) := Complex.exp (Complex.I * (a * x : ℝ))
  have hm : Measurable e := by dsimp [e]; fun_prop
  have hn (x : ℝ) : ‖e x‖ = 1 := by
    dsimp only [e]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hb (x : ℝ) : ‖e x - 1‖ ≤ |a| * |x| := by
    simpa [e, Real.norm_eq_abs, abs_mul] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a * x)
  have ht := cond_sign_test hr hp hs (fun x => e x - 1) (hm.sub measurable_const)
    (by simp [e]) |a| hb
  have hi := hZ.smul_bdd 1 (hm.comp hr).aestronglyMeasurable (ae_of_all _ fun u => (hn (R u)).le)
  have hi1 := hZ.smul_const (1 : ℂ)
  simp_rw [smul_sub] at ht
  rw [integral_sub (f := fun u => Z u • e (R u)) hi hi1,
    integral_smul_const, hmean, zero_smul, sub_zero] at ht
  exact ht

private def gauge (x : ℝ) : ℝ := Real.exp (x ^ 2 / 2)

private lemma gauge_deriv (x : ℝ) : HasDerivAt (fun y : ℝ => (gauge y : ℂ)) (↑(x * gauge x)) x := by
  have h : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
    convert ((hasDerivAt_id x).pow 2).div_const 2 using 1 <;> simp
  simpa only [gauge, mul_comm x] using h.exp.ofReal_comp

-- Integrating factor on the symmetric interval handles both positive and negative frequencies.
private theorem cf_residual_bound (φ D : ℝ → ℂ) (T B : ℝ) (hφ : ∀ x, HasDerivAt φ (D x) x)
    (h0 : φ 0 = 1) (hb : ∀ x, |x| ≤ T → ‖D x + (x : ℂ) * φ x‖ ≤ B) {t : ℝ} (ht : |t| ≤ T) :
    ‖(gauge t : ℂ) * φ t - 1‖ ≤ gauge T * B * |t| := by
  let Q (x : ℝ) := (gauge x : ℂ) * φ x
  let dQ (x : ℝ) := (gauge x : ℂ) * (D x + (x : ℂ) * φ x)
  have M (x : ℝ) : HasDerivAt Q (dQ x) x := by
    convert (gauge_deriv x).mul (hφ x) using 1
    dsimp [dQ]; push_cast; ring
  have hT := (abs_nonneg t).trans ht
  have bnd (x : ℝ) (hx : x ∈ Set.Icc (-T) T) : ‖dQ x‖ ≤ gauge T * B := by
    have h := abs_le.mpr hx
    simp only [dQ, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, gauge,
      abs_of_pos (Real.exp_pos _)]
    have hsq : x ^ 2 ≤ T ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hT])
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith))
      (hb _ h) (norm_nonneg _) (Real.exp_pos _).le
  have e := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (M x).hasDerivWithinAt) bnd
      (show (0 : ℝ) ∈ Set.Icc (-T) T by exact ⟨by linarith, hT⟩)
    (abs_le.mp ht)
  simpa [Q, h0, gauge, Real.norm_eq_abs] using e

private def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * x)

private theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem meas_phase : Measurable phase := by unfold phase; fun_prop

private def den (p h : ℝ) : ℂ := 1 + (p : ℂ) * (phase h - 1)
private def shift (p h : ℝ) : ℂ := (p : ℂ) * (1 - p) * (phase h - 1)

-- The two possible values of a centered Bernoulli variable give an exact linear identity.
private theorem bern_phase_identity (p h x v : ℝ) (hx : x = -p ∨ x = 1 - p) :
    den p h * ((x : ℂ) * phase (h * v)) = shift p h * phase (h * v) +
      phase (h * (1 - p)) * ((x : ℂ) * phase (h * (v - x))) := by
  have he : phase (h * v) = phase (h * (v - x)) * phase (h * x) := by
    rw [← phase_add]; congr 1; ring
  rw [he]
  have h1 : phase (h * (1 - p)) = phase h * phase (h * (-p)) := by rw [← phase_add]; congr 1; ring
  rcases hx with rfl | rfl
    <;> simp only [h1, den, shift, ofReal_neg, ofReal_sub, ofReal_one] <;> ring

private theorem phase_cf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} (hW : Measurable W) (t : ℝ) : charFun (μ.map W) t = ∫ u, phase (t * W u) ∂μ := by
  rw [charFun_apply_real, integral_map hW.aemeasurable (by fun_prop)]
  apply integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [phase, Complex.ofReal_mul, mul_comm Complex.I]

private theorem phase_cf_deriv {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → ℝ} (hW : Measurable W) (hi : Integrable W μ) (t : ℝ) :
    HasDerivAt (charFun (μ.map W)) (Complex.I * ∫ u, (W u : ℂ) * phase (t * W u) ∂μ) t := by
  have h1 : MemLp id 1 (μ.map W) := memLp_one_iff_integrable.mpr
    ((integrable_map_measure measurable_id.aestronglyMeasurable hW.aemeasurable).mpr hi)
  have hone : MemLp id ((1 : ℕ) : ENNReal) (μ.map W) := by simpa using h1
  have hd := ((contDiff_charFun (μ := μ.map W) (n := 1) hone).differentiable_one t).hasDerivAt
  have e := iteratedDeriv_charFun (n := 1) (t := t) hone
  simp only [iteratedDeriv_one, pow_one] at e
  rw [e, integral_map hW.aemeasurable (by fun_prop)] at hd
  simpa only [phase, Complex.ofReal_mul, mul_comm Complex.I] using hd

private theorem bern_error (p h σ t : ℝ) (hσ : 0 < σ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (he : t = σ * h) (hh : |h| ≤ 1 / 2) :
    1 / 2 ≤ ‖den p h‖ ∧ ‖(t : ℂ) * den p h + Complex.I * (σ : ℂ) * (phase h - 1)‖
      ≤ 2 * t ^ 2 / σ := by
  have hy : ‖phase h - 1‖ ≤ |h| := Real.norm_exp_I_mul_ofReal_sub_one_le
  have hdy : ‖(p : ℂ) * (phase h - 1)‖ ≤ |h| := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left hy hp).trans (mul_le_of_le_one_left (abs_nonneg h) hp1)
  constructor
  · have hD := norm_sub_norm_le (1 : ℂ) (den p h)
    rw [norm_one, show (1 : ℂ) - den p h = -((p : ℂ) * (phase h - 1))
      by dsimp [den]; ring, norm_neg] at hD
    linarith
  · have hxnorm : ‖Complex.I * (h : ℂ)‖ ≤ 1 := by
      simpa [Real.norm_eq_abs] using hh.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have htaylor : ‖phase h - 1 - Complex.I * (h : ℂ)‖ ≤ h ^ 2 := by
      simpa [phase, Real.norm_eq_abs] using Complex.norm_exp_sub_one_sub_id_le hxnorm
    have e : (t : ℂ) * den p h + Complex.I * (σ : ℂ) * (phase h - 1) =
        (t : ℂ) * ((p : ℂ) * (phase h - 1)) + (Complex.I * (σ : ℂ)) *
          (phase h - 1 - Complex.I * (h : ℂ)) := by
      rw [he]; simp only [den, ofReal_mul]; linear_combination ((σ : ℂ) * (h : ℂ)) * Complex.I_mul_I
    rw [e]
    calc _ ≤ _ := norm_add_le _ _
         _ ≤ |t| * |h| + σ * h ^ 2 := by
            simp only [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
              abs_of_nonneg hσ.le, abs_of_nonneg hp]
            rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hp] at hdy
            exact add_le_add (mul_le_mul_of_nonneg_left hdy (abs_nonneg _))
              (mul_le_mul_of_nonneg_left htaylor hσ.le)
         _ = _ := by rw [he, abs_mul, abs_of_pos hσ]; field_simp; nlinarith [sq_abs h]

private theorem phase_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) : Integrable (fun u => phase (Y u)) μ :=
  Integrable.of_bound (meas_phase.comp hY).aestronglyMeasurable 1
    (ae_of_all _ fun u => (phase_norm (Y u)).le)

private theorem weighted_phase_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z Y : Ω → ℝ} (hZ : Integrable Z μ) (hY : Measurable Y) :
    Integrable (fun u => (Z u : ℂ) * phase (Y u)) μ :=
  hZ.smul_bdd 1 (meas_phase.comp hY).aestronglyMeasurable
    (ae_of_all _ fun u => (phase_norm (Y u)).le)

private def full {Ω ι : Type*} [Fintype ι] (Z : ι → Ω → ℝ) (u : Ω) := ∑ i, Z i u
private def rest {Ω ι : Type*} [Fintype ι] (Z : ι → Ω → ℝ) (i : ι) (u : Ω) := full Z u - Z i u
private def charRow {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (Z : ι → Ω → ℝ) (σ : ℝ) := charFun (μ.map (fun u => full Z u / σ))
private def remTerm {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (Z : ι → Ω → ℝ) (h : ℝ) := ∑ i, ∫ u, (Z i u : ℂ) * phase (h * rest Z i u) ∂μ

private theorem row_identity {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → ℝ} {p σ t : ℝ} (hσ : 0 < σ)
    (hZ : ∀ i, Measurable (Z i)) (hi : ∀ i, Integrable (Z i) μ)
    (hz : ∀ i u, Z i u = -p ∨ Z i u = 1 - p) (hv : (Fintype.card ι : ℝ) * p * (1 - p) = σ ^ 2) :
    let h := t / σ
    let φ := charRow μ Z σ
    den p h * (deriv φ t + (t : ℂ) * φ t) =
      ((t : ℂ) * den p h + I * (σ : ℂ) * (phase h - 1)) * φ t +
      (I / (σ : ℂ)) * phase (h * (1 - p)) * remTerm μ Z h := by
  let h := t / σ
  let W := fun u => full Z u / σ
  have hmS : Measurable (full Z) := Finset.measurable_sum _ fun i _ => hZ i
  have hmW : Measurable W := hmS.div_const σ
  have hiS : Integrable (full Z) μ := integrable_finsetSum _ fun i _ => hi i
  have hiW : Integrable W μ := hiS.div_const σ
  let φ := charRow μ Z σ t
  let P := fun u => phase (t * W u)
  have hP : Integrable P μ := phase_integrable (measurable_const.mul hmW)
  have φeq : φ = ∫ u, P u ∂μ := phase_cf hmW t
  let V := fun i => ∫ u, (Z i u : ℂ) * P u ∂μ
  let J := fun i => ∫ u, (Z i u : ℂ) * phase (h * rest Z i u) ∂μ
  have hiV (i) : Integrable (fun u => (Z i u : ℂ) * P u) μ :=
    weighted_phase_int (hi i) (measurable_const.mul hmW)
  have hiJ (i) : Integrable (fun u => (Z i u : ℂ) * phase (h * rest Z i u)) μ :=
    weighted_phase_int (hi i) (measurable_const.mul (hmS.sub (hZ i)))
  have point (i u) : den p h * ((Z i u : ℂ) * P u) =
    shift p h * P u + phase (h * (1 - p)) * ((Z i u : ℂ) * phase (h * rest Z i u)) := by
    have htW : t * W u = h * full Z u := by dsimp [W, h]; ring
    simpa only [P, htW, rest] using bern_phase_identity p h (Z i u) (full Z u) (hz i u)
  have idrow (i) : den p h * V i = shift p h * φ + phase (h * (1 - p)) * J i := by
    dsimp only [V, J]; rw [φeq, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    rw [← integral_add (hP.const_mul _) ((hiJ i).const_mul _)]
    exact integral_congr_ae (ae_of_all _ (point i))
  have sumId := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => idrow i)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at sumId
  have sumV : (∑ i, V i) = (σ : ℂ) * (∫ u, (W u : ℂ) * P u ∂μ) := by
    dsimp only [V]; rw [← integral_finsetSum _ (fun i _ => hiV i), ← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun u => ?_)
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    change (full Z u : ℂ) * _ = (σ : ℂ) * (((full Z u / σ : ℝ) : ℂ) * _)
    have hn : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    push_cast; field_simp
  have hder := (phase_cf_deriv hmW hiW t).deriv
  have hvar : (Fintype.card ι : ℂ) * (p : ℂ) * (1 - (p : ℂ)) = (σ : ℂ) ^ 2 := by exact_mod_cast hv
  change den p h * (deriv (charFun (μ.map W)) t + (t : ℂ) * φ) = _
  rw [hder]
  change den p h * (I * (∫ u, (W u : ℂ) * P u ∂μ) + (t : ℂ) * φ) =
    ((t : ℂ) * den p h + I * (σ : ℂ) * (phase h - 1)) * φ +
      (I / (σ : ℂ)) * phase (h * (1 - p)) * (∑ i, J i)
  rw [sumV, shift] at sumId
  have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  field_simp
  linear_combination I * sumId + I * φ * (phase h - 1) * hvar

private theorem row_residual {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → ℝ} {p σ ε t : ℝ} (hσ : 0 < σ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hZ : ∀ i, Measurable (Z i)) (hi : ∀ i, Integrable (Z i) μ)
    (hzero : ∀ i, ∫ u, Z i u ∂μ = 0) (hz : ∀ i u, Z i u = -p ∨ Z i u = 1 - p)
    (hv : (Fintype.card ι : ℝ) * p * (1 - p) = σ ^ 2)
    (hprod : ∀ i, Integrable (fun u => Z i u * rest Z i u) μ)
    (hsign : ∀ i, ∀ᵐ u ∂μ, 0 ≤ μ[fun u => Z i u * rest Z i u |
      MeasurableSpace.comap (rest Z i) (borel ℝ)] u)
    (hbound : (∑ i, ∫ u, Z i u * rest Z i u ∂μ) ≤ σ ^ 2 * ε) (ht : |t / σ| ≤ 1 / 2) :
    let φ := charRow μ Z σ
    ‖deriv φ t + (t : ℂ) * φ t‖ ≤ 4 * t ^ 2 / σ + 2 * |t| * ε := by
  let h := t / σ
  let φ := charRow μ Z σ
  have hmS : Measurable (full Z) := Finset.measurable_sum _ fun i _ => hZ i
  have hnorm : ‖φ t‖ ≤ 1 := norm_charFun_le_one (μ := μ.map (fun u => full Z u / σ)) t
  have hJ : ‖remTerm μ Z h‖ ≤ |h| * (σ ^ 2 * ε) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ i, |h| * ∫ u, Z i u * rest Z i u ∂μ := Finset.sum_le_sum fun i _ =>
           cond_sign_char (hi i) (hzero i) (hmS.sub (hZ i)) (hprod i) (hsign i) h
         _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
  have hE := bern_error p h σ t hσ hp hp1 (by dsimp [h]; field_simp) ht
  have he := row_identity (t := t) hσ hZ hi hz hv
  have key := congrArg norm he
  change ‖den p h * (deriv φ t + (t : ℂ) * φ t)‖ = _ at key
  rw [norm_mul] at key
  have K : 1 / 2 * ‖deriv φ t + (t : ℂ) * φ t‖ ≤ 2 * t ^ 2 / σ + (1 / σ) * (|h| * (σ ^ 2 * ε)) := by
    refine (mul_le_mul_of_nonneg_right hE.1 (norm_nonneg _)).trans
      (key.le.trans ((norm_add_le _ _).trans ?_))
    rw [norm_mul, norm_mul (I / (σ : ℂ) * _), norm_mul (I / (σ : ℂ)), norm_div, norm_I, norm_real,
      Real.norm_eq_abs, abs_of_pos hσ, phase_norm, mul_one]
    refine add_le_add (
      (mul_le_mul hE.2 hnorm (norm_nonneg _) (by positivity)).trans_eq (mul_one _)) ?_
    exact mul_le_mul_of_nonneg_left hJ (by positivity)
  dsimp only [h] at K
  rw [abs_div, abs_of_pos hσ] at K
  have eqn : 1 / σ * (|t| / σ * (σ ^ 2 * ε)) = |t| * ε := by field_simp
  rw [eqn] at K
  change ‖deriv φ t + (t : ℂ) * φ t‖ ≤ _
  convert mul_le_mul_of_nonneg_left K (show (0 : ℝ) ≤ 2 by norm_num) using 1 <;> ring

open ProbabilityTheory.FiniteFamily Finset

/-- On a compact interval, the conditional sign bounds the characteristic-function error by
terms depending only on the marginal variance scale and the total off-diagonal covariance. -/
public theorem binary_char_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) {p σ ε : ℝ}
    (hσ : 0 < σ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hm : ∀ i, Measurable (X i)) (hbin : ∀ i u, X i u = 0 ∨ X i u = 1)
    (hpX : ∀ i, (∫ u, X i u ∂μ) = p) (hv : (Fintype.card ι : ℝ) * p * (1 - p) = σ ^ 2)
    (hsign : ConditionalSign μ X)
    (hoff : (∑ i, ∑ j ∈ univ.erase i, covariance (X i) (X j) μ) ≤ σ ^ 2 * ε)
    (t : ℝ) (ht : |t| ≤ σ / 2) :
    let W := fun u => (∑ i, centered μ X i u) / σ
    ‖(Real.exp (t ^ 2 / 2) : ℂ) * charFun (μ.map W) t - 1‖ ≤
      Real.exp (t ^ 2 / 2) * (4 * t ^ 2 / σ + 2 * |t| * ε) * |t| := by
  let Z := centered μ X
  have hZ (i) : Measurable (Z i) := (hm i).sub measurable_const
  have hL (i) : MemLp (X i) 2 μ := .of_bound (hm i).aestronglyMeasurable 1 (ae_of_all _ fun u => by
    rcases hbin i u with e | e <;> simp [e])
  have hZi (i) : MemLp (Z i) 2 μ := (hL i).sub (memLp_const _)
  have hint (i) : Integrable (Z i) μ := (hZi i).integrable (by norm_num)
  have hz (i u) : Z i u = -p ∨ Z i u = 1 - p := by
    rcases hbin i u with e | e <;> simp [Z, centered, hpX, e]
  have hm0 (i) : ∫ u, Z i u ∂μ = 0 := by
    dsimp only [Z, centered]
    rw [integral_sub ((hL i).integrable (by norm_num)) (integrable_const _)]; simp
  have hr2 (i) : MemLp (rest Z i) 2 μ := (memLp_finsetSum _ (fun j _ => hZi j)).sub (hZi i)
  have hprod (i) : Integrable (fun u => Z i u * rest Z i u) μ := (hZi i).integrable_mul (hr2 i)
  have hrow (i) : (∫ u, Z i u * rest Z i u ∂μ) = ∑ j ∈ univ.erase i, covariance (X i) (X j) μ := by
    have e (u) : Z i u * rest Z i u = ∑ j ∈ univ.erase i, Z i u * Z j u := by
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (mem_univ i)]; rfl
    simp_rw [e]; rw [integral_finsetSum (univ.erase i)
      (f := fun j u => Z i u * Z j u) fun j _ => (hZi i).integrable_mul (hZi j)]; rfl
  have hb : (∑ i, ∫ u, Z i u * rest Z i u ∂μ) ≤ σ ^ 2 * ε := by simp_rw [hrow]; exact hoff
  let φ := charRow μ Z σ
  have hmW : Measurable (fun u => full Z u / σ) :=
    (Finset.measurable_sum _ fun i _ => hZ i).div_const σ
  have hiW : Integrable (fun u => full Z u / σ) μ :=
    (integrable_finsetSum _ fun i _ => hint i).div_const _
  have hder x : HasDerivAt φ (deriv φ x) x := (phase_cf_deriv hmW hiW x).differentiableAt.hasDerivAt
  have h0 : φ 0 = 1 := by dsimp [φ, charRow]; simp
  have hbd (x : ℝ) (hx : |x| ≤ |t|) : ‖deriv φ x + (x : ℂ) * φ x‖
    ≤ 4 * t ^ 2 / σ + 2 * |t| * ε := by
    have hxs : |x / σ| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ]; linarith
    refine (row_residual hσ hp hp1 hZ hint hm0 hz hv hprod hsign hb hxs).trans ?_
    apply add_le_add
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sq_le_sq.mpr hx) (by norm_num)) hσ.le
    · gcongr
  simpa only [gauge, sq_abs, φ, charRow, Z, full] using
    cf_residual_bound φ (deriv φ) |t| _ hder h0 hbd (t := t) le_rfl

end ProbabilityTheory.FiniteFamily
