/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.SecondDerivative

/-!
# Smooth maxima of two functions and logarithmic gluing

For `ε > 0`, `smoothMax ε a b` lies between `max a b - ε` and `max a b + ε`, and equals `b` if
`a + ε ≤ b`. For `C²` inputs the second directional derivative is bounded below by the
`smoothMaxWeight` convex combination of theirs (`secondDeriv_smoothMax`). For a finite log-sum
`δ * log (∑ i, θᵢ ^ 2 * exp (wᵢ / δ))` with `C²` weights and inputs, `δ > 0` and positive sum,
`secondDeriv_logsum` includes extra terms from derivatives of the weights.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open Complex Set MeasureTheory
open scoped ContDiff Topology

variable {n : ℕ}

-- A smooth nondecreasing function of a real variable with values in `[0, 1]`, which vanishes for
-- `t ≤ -1` and equals `1` for `1 ≤ t`. It is the derivative of `smoothPosPart`.
def smoothStep (t : ℝ) : ℝ := Real.smoothTransition ((t + 1) / 2)

-- The integral of `smoothStep` from `-1` to `t`: a smooth convex function which vanishes for
-- `t ≤ -1` and has slope one for `1 ≤ t`.
def smoothPosPart (t : ℝ) : ℝ := ∫ s in (-1 : ℝ)..t, smoothStep s

theorem smoothStep_contDiff : ContDiff ℝ ∞ smoothStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

theorem smoothStep_nonneg (t : ℝ) : 0 ≤ smoothStep t := Real.smoothTransition.nonneg _

theorem smoothStep_le_one (t : ℝ) : smoothStep t ≤ 1 := Real.smoothTransition.le_one _

private theorem smoothStep_mono : Monotone smoothStep :=
    fun a b h ↦ Real.smoothTransition.monotone (by linarith)

private theorem smoothStep_zero {t : ℝ} (h : t ≤ -1) : smoothStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem smoothStep_one {t : ℝ} (h : 1 ≤ t) : smoothStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem hasDerivAt_smoothPosPart (t : ℝ) : HasDerivAt smoothPosPart (smoothStep t) t :=
  intervalIntegral.integral_hasDerivAt_right (smoothStep_contDiff.continuous.intervalIntegrable _ _)
    smoothStep_contDiff.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    smoothStep_contDiff.continuous.continuousAt

private theorem deriv_smoothPosPart : deriv smoothPosPart = smoothStep :=
    by funext t; exact (hasDerivAt_smoothPosPart t).deriv

theorem smoothPosPart_contDiff : ContDiff ℝ ∞ smoothPosPart := by
  rw [contDiff_infty_iff_deriv, deriv_smoothPosPart]
  exact ⟨fun t ↦ (hasDerivAt_smoothPosPart t).differentiableAt, smoothStep_contDiff⟩

private theorem smoothPosPart_zero {t : ℝ} (h : t ≤ -1) : smoothPosPart t = 0 := by
  rw [smoothPosPart, intervalIntegral.integral_symm, neg_eq_zero]
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
  · simp
  · intro s hs
    rw [uIcc_of_le h] at hs
    exact smoothStep_zero hs.2

private theorem smoothPosPart_nonneg (t : ℝ) : 0 ≤ smoothPosPart t := by
  rcases le_total t (-1) with h | h
  · rw [smoothPosPart_zero h]
  · exact intervalIntegral.integral_nonneg h fun s _ ↦ smoothStep_nonneg s

private theorem smoothPosPart_le (t : ℝ) : smoothPosPart t ≤ max 0 t + 1 := by
  rcases le_total t (-1) with h | h
  · rw [smoothPosPart_zero h]; positivity
  · have : smoothPosPart t ≤ ∫ s in (-1 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_mono_on h (smoothStep_contDiff.continuous.intervalIntegrable _ _)
        (by simp) fun s _ ↦ smoothStep_le_one s
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    linarith [le_max_right 0 t]

private theorem sub_one_le_smoothPosPart (t : ℝ) : t - 1 ≤ smoothPosPart t := by
  rcases le_total t 1 with h | h
  · linarith [smoothPosPart_nonneg t]
  · have h1 : smoothPosPart t = smoothPosPart 1 + ∫ s in (1 : ℝ)..t, smoothStep s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (smoothStep_contDiff.continuous.intervalIntegrable _ _)
        (smoothStep_contDiff.continuous.intervalIntegrable _ _)).symm
    have h2 : ∫ s in (1 : ℝ)..t, smoothStep s = t - 1 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
      · simp
      · intro s hs
        rw [uIcc_of_le h] at hs
        exact smoothStep_one hs.1
    linarith [smoothPosPart_nonneg 1]

private theorem smoothPosPart_sub_mul_le (t : ℝ) : smoothPosPart t - t * smoothStep t ≤ 1 := by
  have h0 : smoothPosPart 0 ≤ 1 := by simpa using smoothPosPart_le 0
  have key : smoothPosPart t - smoothPosPart 0 ≤ t * smoothStep t := by
    have h1 : smoothPosPart t = smoothPosPart 0 + ∫ s in (0 : ℝ)..t, smoothStep s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (smoothStep_contDiff.continuous.intervalIntegrable _ _)
        (smoothStep_contDiff.continuous.intervalIntegrable _ _)).symm
    rcases le_total 0 t with h | h
    · have : ∫ s in (0 : ℝ)..t, smoothStep s ≤ ∫ s in (0 : ℝ)..t, smoothStep t :=
        intervalIntegral.integral_mono_on h (smoothStep_contDiff.continuous.intervalIntegrable _ _)
          (by simp) fun s hs ↦ smoothStep_mono hs.2
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
      linarith
    · have : ∫ s in t..(0 : ℝ), smoothStep t ≤ ∫ s in t..(0 : ℝ), smoothStep s :=
        intervalIntegral.integral_mono_on h (by simp)
          (smoothStep_contDiff.continuous.intervalIntegrable _ _) fun s hs ↦ smoothStep_mono hs.1
      simp only [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at this
      rw [intervalIntegral.integral_symm] at h1
      linarith
  linarith

-- A smooth version of the maximum of `a` and `b` at scale `ε`, defined as
-- `b + ε * smoothPosPart ((a - b) / ε)`. For `ε > 0` it equals `b` if `a + ε ≤ b`, and it differs
-- from `a` by a constant which depends only on `ε` if `b + ε ≤ a`.
def smoothMax (ε a b : ℝ) : ℝ := b + ε * smoothPosPart ((a - b) / ε)

theorem smoothMax_eq_right {ε a b : ℝ} (hε : 0 < ε) (h : a + ε ≤ b) : smoothMax ε a b = b := by
  rw [smoothMax, smoothPosPart_zero, mul_zero, add_zero]
  rw [div_le_iff₀ hε]; linarith

theorem le_smoothMax_left {ε a b : ℝ} (hε : 0 < ε) : a - ε ≤ smoothMax ε a b := by
  have := sub_one_le_smoothPosPart ((a - b) / ε)
  have h2 := mul_le_mul_of_nonneg_left this hε.le
  rw [mul_sub, mul_div_cancel₀ _ hε.ne'] at h2
  rw [smoothMax]; linarith

theorem le_smoothMax_right {ε a b : ℝ} (hε : 0 < ε) : b ≤ smoothMax ε a b := by
  rw [smoothMax]; linarith [mul_nonneg hε.le (smoothPosPart_nonneg ((a - b) / ε))]

theorem smoothMax_le {ε a b : ℝ} (hε : 0 < ε) : smoothMax ε a b ≤ max a b + ε := by
  have h2 := mul_le_mul_of_nonneg_left (smoothPosPart_le ((a - b) / ε)) hε.le
  have h3 : ε * max 0 ((a - b) / ε) = max 0 (a - b) := by
    rw [mul_max_of_nonneg _ _ hε.le, mul_zero, mul_div_cancel₀ _ hε.ne']
  rw [mul_add, h3, mul_one] at h2
  rw [smoothMax]
  rcases le_total a b with h | h
  · rw [max_eq_left (by linarith)] at h2; rw [max_eq_right h]; linarith
  · rw [max_eq_right (by linarith)] at h2; rw [max_eq_left h]; linarith

-- The weight `smoothStep ((a - b) / ε)` of `a` in the smooth maximum of `a` and `b` at scale `ε`.
-- It lies in `[0, 1]`.
def smoothMaxWeight (ε a b : ℝ) : ℝ := smoothStep ((a - b) / ε)

theorem smoothMax_le_weight {ε a b : ℝ} (hε : 0 < ε) :
    smoothMax ε a b ≤ (1 - smoothMaxWeight ε a b) * b + smoothMaxWeight ε a b * a + ε := by
  have h2 := mul_le_mul_of_nonneg_left (smoothPosPart_sub_mul_le ((a - b) / ε)) hε.le
  have h3 : ε * ((a - b) / ε * smoothStep ((a - b) / ε)) = (a - b) * smoothStep ((a - b) / ε) := by
    field_simp
  rw [mul_sub, h3, mul_one] at h2
  rw [smoothMax, smoothMaxWeight]; linarith

theorem secondDeriv_smoothMax {a b : En n → ℝ} {z : En n} (ha : ContDiffAt ℝ 2 a z)
    (hb : ContDiffAt ℝ 2 b z) {ε : ℝ} (hε : 0 < ε) (u : En n) :
    (1 - smoothMaxWeight ε (a z) (b z)) * secondDeriv b z u +
      smoothMaxWeight ε (a z) (b z) * secondDeriv a z u ≤
      secondDeriv (fun y ↦ smoothMax ε (a y) (b y)) z u := by
  have hab : ContDiffAt ℝ 2 (fun y ↦ (a y - b y) / ε) z := (ha.sub hb).div_const ε
  have hψ : ContDiffAt ℝ 2 smoothPosPart ((a z - b z) / ε) :=
    (smoothPosPart_contDiff.of_le (by simp)).contDiffAt
  have h1 : secondDeriv (fun y ↦ (a y - b y) / ε) z u =
    (secondDeriv a z u - secondDeriv b z u) / ε := by
    have h2 : (fun y ↦ (a y - b y) / ε) = fun y ↦ ε⁻¹ * (a y + (-1) * b y) := by
      funext y; field_simp; ring
    have hb' : ContDiffAt ℝ 2 (fun y ↦ (-1) * b y) z := contDiffAt_const.mul hb
    rw [h2, secondDeriv_const_mul (ha.add hb'), secondDeriv_add ha hb', secondDeriv_const_mul hb]
    field_simp; ring
  have h3 : secondDeriv (fun y ↦ smoothMax ε (a y) (b y)) z u = secondDeriv b z u +
      ε * (deriv smoothStep ((a z - b z) / ε) *
        (fderiv ℝ (fun y ↦ (a y - b y) / ε) z u) ^ 2 +
        smoothStep ((a z - b z) / ε) * ((secondDeriv a z u - secondDeriv b z u) / ε)) := by
    have h4 : ContDiffAt ℝ 2 (smoothPosPart ∘ fun y ↦ (a y - b y) / ε) z := ContDiffAt.comp z hψ hab
    simp only [Function.comp_def] at h4
    have h5 : (fun y ↦ smoothMax ε (a y) (b y)) =
      fun y ↦ b y + ε * smoothPosPart ((a y - b y) / ε) := rfl
    rw [h5, secondDeriv_add hb (contDiffAt_const.mul h4), secondDeriv_const_mul h4,
      secondDeriv_comp hψ hab, h1, deriv_smoothPosPart]
  have h6 : 0 ≤ deriv smoothStep ((a z - b z) / ε) := smoothStep_mono.deriv_nonneg
  have h7 : ε * (smoothStep ((a z - b z) / ε) * ((secondDeriv a z u - secondDeriv b z u) / ε)) =
      smoothStep ((a z - b z) / ε) * (secondDeriv a z u - secondDeriv b z u) := by field_simp
  rw [h3, mul_add, h7, smoothMaxWeight]
  have h8 : 0 ≤ ε * (deriv smoothStep ((a z - b z) / ε) *
      (fderiv ℝ (fun y ↦ (a y - b y) / ε) z u) ^ 2) := by positivity
  linarith

theorem secondDeriv_logsum {ι : Type*} (s : Finset ι) {θ w : ι → En n → ℝ} {z : En n}
    (hθ : ∀ i ∈ s, ContDiffAt ℝ 2 (θ i) z) (hw : ∀ i ∈ s, ContDiffAt ℝ 2 (w i) z) {δ : ℝ}
    (hδ : 0 < δ) (hF : 0 < ∑ i ∈ s, θ i z * θ i z * Real.exp (δ⁻¹ * w i z)) (u : En n) :
    ∑ i ∈ s, (θ i z * θ i z * Real.exp (δ⁻¹ * w i z) /
          ∑ j ∈ s, θ j z * θ j z * Real.exp (δ⁻¹ * w j z)) * secondDeriv (w i) z u +
        2 * δ * ∑ i ∈ s,
          (Real.exp (δ⁻¹ * w i z) / ∑ j ∈ s, θ j z * θ j z * Real.exp (δ⁻¹ * w j z)) *
            (2 * θ i z * secondDeriv (θ i) z u - 1 / 2 * secondDeriv (fun y ↦ θ i y * θ i y) z u) ≤
      secondDeriv
        (fun y ↦ δ * Real.log (∑ i ∈ s, θ i y * θ i y * Real.exp (δ⁻¹ * w i y))) z u := by
  set F : En n → ℝ := fun y ↦ ∑ i ∈ s, θ i y * θ i y * Real.exp (δ⁻¹ * w i y) with hFdef
  have hF' : 0 < F z := hF
  have hw' : ∀ i ∈ s, ContDiffAt ℝ 2 (fun y ↦ δ⁻¹ * w i y) z := fun i hi ↦
    contDiffAt_const.mul (hw i hi)
  have hE : ∀ i ∈ s, ContDiffAt ℝ 2 (fun y ↦ Real.exp (δ⁻¹ * w i y)) z := fun i hi ↦
    (hw' i hi).exp
  have hT : ∀ i ∈ s, ContDiffAt ℝ 2 (fun y ↦ θ i y * θ i y) z := fun i hi ↦
    (hθ i hi).mul (hθ i hi)
  have hTE : ∀ i ∈ s, ContDiffAt ℝ 2 (fun y ↦ θ i y * θ i y * Real.exp (δ⁻¹ * w i y)) z :=
    fun i hi ↦ (hT i hi).mul (hE i hi)
  have hFc : ContDiffAt ℝ 2 F z := ContDiffAt.sum hTE
  have hlog : ContDiffAt ℝ 2 (fun y ↦ Real.log (F y)) z := hFc.log hF'.ne'
  have h1 : secondDeriv (fun y ↦ δ * Real.log (F y)) z u =
      δ * (secondDeriv F z u / F z - (fderiv ℝ F z u / F z) ^ 2) := by
    rw [secondDeriv_const_mul hlog, secondDeriv_log hFc hF'.ne']
  set e : ι → ℝ := fun i ↦ Real.exp (δ⁻¹ * w i z) with he
  set t : ι → ℝ := fun i ↦ θ i z with ht
  set dt' : ι → ℝ := fun i ↦ fderiv ℝ (θ i) z u with hdt
  set dw : ι → ℝ := fun i ↦ δ⁻¹ * fderiv ℝ (w i) z u with hdw
  have hepos : ∀ i, 0 < e i := fun i ↦ Real.exp_pos _
  have hfw : ∀ i ∈ s, fderiv ℝ (fun y ↦ δ⁻¹ * w i y) z u = dw i := fun i hi ↦ by
    have h2 : fderiv ℝ (fun y ↦ δ⁻¹ * w i y) z = δ⁻¹ • fderiv ℝ (w i) z :=
      fderiv_const_mul ((hw i hi).differentiableAt (by norm_num)) _
    rw [h2]; rfl
  have hfE : ∀ i ∈ s, fderiv ℝ (fun y ↦ Real.exp (δ⁻¹ * w i y)) z u = e i * dw i := fun i hi ↦ by
    have h2 : fderiv ℝ (fun y ↦ Real.exp (δ⁻¹ * w i y)) z =
      Real.exp (δ⁻¹ * w i z) • fderiv ℝ (fun y ↦ δ⁻¹ * w i y) z :=
      fderiv_exp ((hw' i hi).differentiableAt (by norm_num))
    rw [h2]; simp only [smul_apply, smul_eq_mul, hfw i hi, he]
  have hfT : ∀ i ∈ s, fderiv ℝ (fun y ↦ θ i y * θ i y) z u = 2 * t i * dt' i := fun i hi ↦ by
    have h2 : fderiv ℝ (fun y ↦ θ i y * θ i y) z = θ i z • fderiv ℝ (θ i) z +
        θ i z • fderiv ℝ (θ i) z :=
      fderiv_fun_mul ((hθ i hi).differentiableAt (by norm_num))
        ((hθ i hi).differentiableAt (by norm_num))
    rw [h2]; simp only [add_apply, smul_apply, smul_eq_mul, ht, hdt]; ring
  have hd2T : ∀ i ∈ s, secondDeriv (fun y ↦ θ i y * θ i y) z u =
      2 * t i * secondDeriv (θ i) z u + 2 * dt' i ^ 2 := fun i hi ↦ by
    rw [secondDeriv_mul (hθ i hi) (hθ i hi)]; simp only [ht, hdt]; ring
  have hd2E : ∀ i ∈ s, secondDeriv (fun y ↦ Real.exp (δ⁻¹ * w i y)) z u =
      e i * (dw i ^ 2 + δ⁻¹ * secondDeriv (w i) z u) := fun i hi ↦ by
    rw [secondDeriv_exp (hw' i hi), hfw i hi, secondDeriv_const_mul (hw i hi)]
  have hd2F : secondDeriv F z u = ∑ i ∈ s,
    e i * (t i ^ 2 * (dw i ^ 2 + δ⁻¹ * secondDeriv (w i) z u) +
      4 * t i * dt' i * dw i + secondDeriv (fun y ↦ θ i y * θ i y) z u) := by
    rw [hFdef, secondDeriv_sum s hTE]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [secondDeriv_mul (hT i hi) (hE i hi), hd2E i hi, hfE i hi, hfT i hi]
    simp only [ht, he]; ring
  have hdF : fderiv ℝ F z u = ∑ i ∈ s, (Real.sqrt (e i) * t i) *
      (Real.sqrt (e i) * (t i * dw i + 2 * dt' i)) := by
    have h2 : fderiv ℝ F z = ∑ i ∈ s,
        fderiv ℝ (fun y ↦ θ i y * θ i y * Real.exp (δ⁻¹ * w i y)) z :=
      fderiv_fun_sum fun i hi ↦ (hTE i hi).differentiableAt (by norm_num)
    rw [h2, sum_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h3 : fderiv ℝ (fun y ↦ θ i y * θ i y * Real.exp (δ⁻¹ * w i y)) z =
        (θ i z * θ i z) • fderiv ℝ (fun y ↦ Real.exp (δ⁻¹ * w i y)) z +
        Real.exp (δ⁻¹ * w i z) • fderiv ℝ (fun y ↦ θ i y * θ i y) z :=
      fderiv_fun_mul ((hT i hi).differentiableAt (by norm_num))
        ((hE i hi).differentiableAt (by norm_num))
    rw [h3]
    simp only [add_apply, smul_apply, smul_eq_mul, hfE i hi, hfT i hi]
    have h4 : Real.sqrt (e i) * Real.sqrt (e i) = e i := Real.mul_self_sqrt (hepos i).le
    calc θ i z * θ i z * (e i * dw i) + Real.exp (δ⁻¹ * w i z) * (2 * t i * dt' i)
        = e i * (t i * (t i * dw i + 2 * dt' i)) := by simp only [ht, he]; ring
      _ = (Real.sqrt (e i) * Real.sqrt (e i)) * (t i * (t i * dw i + 2 * dt' i)) := by rw [h4]
      _ = _ := by ring
  have hCS : (fderiv ℝ F z u) ^ 2 ≤ F z * ∑ i ∈ s, e i * (t i * dw i + 2 * dt' i) ^ 2 := by
    rw [hdF]
    refine (Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans (le_of_eq ?_)
    congr 1
    · rw [hFdef]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hepos i).le]; simp only [ht, he]; ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hepos i).le]
  have h5 : (fderiv ℝ F z u / F z) ^ 2 ≤ (∑ i ∈ s, e i * (t i * dw i + 2 * dt' i) ^ 2) / F z := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hF']
    calc (fderiv ℝ F z u) ^ 2 * F z ≤
        (F z * ∑ i ∈ s, e i * (t i * dw i + 2 * dt' i) ^ 2) * F z :=
          mul_le_mul_of_nonneg_right hCS hF'.le
      _ = _ := by ring
  rw [h1]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sub_le_sub_left h5 _) hδ.le)
  rw [hd2F, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h6 : F z ≠ 0 := hF'.ne'
  change θ i z * θ i z * e i / F z * secondDeriv (w i) z u + 2 * δ * (e i / F z *
    (2 * θ i z * secondDeriv (θ i) z u - 1 / 2 * secondDeriv (fun y ↦ θ i y * θ i y) z u)) = _
  rw [hd2T i hi]
  simp only [ht]
  field_simp
  ring

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
