/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Complex
import MathlibExt.Analysis.Complex.CircleMeanSquare

/-!
# The area theorem for two coefficients

If `1 / z + b₁ z + b₂ z² + ⋯` is holomorphic and injective on the punctured unit disc, then
`|b₁|² + 2 |b₂|² ≤ 1`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology Real
open scoped ENNReal ComplexConjugate
open MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted (taylorCoeff)

namespace MathlibExt.Analysis.Complex.AreaTheoremTwoCoefficients

open CircleMeanSquare

/-- For `G` injective on a measurable set `A` with complex derivative `G'`, and `φ : ℂ → [0, ∞]`,
`∫_{G(A)} φ = ∫_A |G'(z)|² φ(G z) dz`. -/
theorem lintegral_image_eq_lintegral_norm_deriv_sq_mul {A : Set ℂ} (hA : MeasurableSet A)
    {G G' : ℂ → ℂ} (hG : ∀ z ∈ A, HasDerivAt G (G' z) z) (hinj : InjOn G A) (φ : ℂ → ℝ≥0∞) :
    ∫⁻ v in G '' A, φ v = ∫⁻ z in A, ENNReal.ofReal (‖G' z‖ ^ 2) * φ (G z) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA
    (fun z hz => ((hG z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hinj φ]
  refine setLIntegral_congr_fun hA fun z _ => ?_
  congr 2
  have h : ((ContinuousLinearMap.toSpanSingleton ℂ (G' z)).restrictScalars ℝ : ℂ →ₗ[ℝ] ℂ) =
      Algebra.lmul ℝ ℂ (G' z) := by
    ext
    simp [mul_comm]
  rw [ContinuousLinearMap.det, h, ← Algebra.norm_apply, Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq, abs_of_nonneg (by positivity)]

/-- `∫ max (1 - |v|² / X) 0 = π X / 2`, as a lower integral. -/
private theorem lintegral_one_sub_div {X : ℝ} (hX : 0 < X) :
    ∫⁻ v : ℂ, ENNReal.ofReal (1 - ‖v‖ ^ 2 / X) = ENNReal.ofReal (π * X / 2) := by
  have hsq : √X ^ 2 = X := Real.sq_sqrt hX.le
  have hc : Continuous fun v : ℂ => max (1 - ‖v‖ ^ 2 / X) 0 := by fun_prop
  have hsupp : HasCompactSupport fun v : ℂ => max (1 - ‖v‖ ^ 2 / X) 0 := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (√X)) fun v hv => ?_
    rw [mem_closedBall_zero_iff, not_le] at hv
    refine max_eq_right ?_
    rw [sub_nonpos, one_le_div hX, ← hsq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg X) hv.le 2
  have h1 : ∫⁻ v : ℂ, ENNReal.ofReal (1 - ‖v‖ ^ 2 / X) =
      ENNReal.ofReal (∫ v : ℂ, max (1 - ‖v‖ ^ 2 / X) 0) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hsupp)
      (.of_forall fun v => le_max_right _ _)]
    refine lintegral_congr fun v => ?_
    rw [ENNReal.ofReal_max]
    simp
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) • max (1 - y ^ 2 / X) 0 = X / 4 := by
    have h3 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) • max (1 - y ^ 2 / X) 0 =
        ∫ y in Ioc (0 : ℝ) (√X), (y - y ^ 3 / X) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [Complex.finrank_real_complex]
      by_cases hy : y ∈ Ioc 0 (√X)
      · have h5 : y ^ 2 / X ≤ 1 := by
          rw [div_le_one hX, ← hsq]
          exact pow_le_pow_left₀ hy.1.le hy.2 2
        rw [indicator_of_mem hy, indicator_of_mem (show y ∈ Ioi 0 from hy.1),
          max_eq_left (by linarith), smul_eq_mul]
        ring
      · rw [indicator_of_notMem hy]
        by_cases hy0 : y ∈ Ioi (0 : ℝ)
        · have h5 : 1 ≤ y ^ 2 / X := by
            rw [one_le_div hX, ← hsq]
            exact pow_le_pow_left₀ (Real.sqrt_nonneg X)
              (not_le.mp fun hcon => hy ⟨hy0, hcon⟩).le 2
          rw [indicator_of_mem hy0, max_eq_right (by linarith), smul_zero]
        · rw [indicator_of_notMem hy0]
    have h4 : ∀ y ∈ uIcc 0 (√X), HasDerivAt (fun y => y ^ 2 / 2 - y ^ 4 / (4 * X))
        (y - y ^ 3 / X) y := by
      intro y _
      refine (((hasDerivAt_pow 2 y).div_const 2).sub
        ((hasDerivAt_pow 4 y).div_const (4 * X))).congr_deriv ?_
      field_simp
      push_cast
      ring
    rw [h3, ← intervalIntegral.integral_of_le (Real.sqrt_nonneg X),
      intervalIntegral.integral_eq_sub_of_hasDerivAt h4
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      show √X ^ 4 = (√X ^ 2) ^ 2 by ring, hsq]
    field_simp
    ring
  rw [h1, integral_fun_norm_addHaar volume (fun y => max (1 - y ^ 2 / X) 0), h2]
  congr 1
  simp only [Complex.finrank_real_complex, Measure.real, Complex.volume_ball, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.coe_toReal, NNReal.coe_real_pi, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- The image of an injective function, weighted by `|v|² / X`, and its area. -/
private theorem lintegral_norm_deriv_sq_le {A : Set ℂ} (hA : MeasurableSet A) {G G' : ℂ → ℂ}
    (hG : ∀ z ∈ A, HasDerivAt G (G' z) z) (hinj : InjOn G A) {X : ℝ} (hX : 0 < X) :
    ∫⁻ z in A, ENNReal.ofReal (‖G' z‖ ^ 2) ≤
      (∫⁻ z in A, ENNReal.ofReal (‖G z * G' z‖ ^ 2 / X)) + ENNReal.ofReal (π * X / 2) := by
  have h1 := lintegral_image_eq_lintegral_norm_deriv_sq_mul hA hG hinj (fun _ => 1)
  have h2 := lintegral_image_eq_lintegral_norm_deriv_sq_mul hA hG hinj
    (fun v => ENNReal.ofReal (‖v‖ ^ 2 / X))
  simp only [mul_one] at h1
  have h3 : ∫⁻ z in A, ENNReal.ofReal (‖G z * G' z‖ ^ 2 / X) =
      ∫⁻ v in G '' A, ENNReal.ofReal (‖v‖ ^ 2 / X) := by
    rw [h2]
    refine lintegral_congr fun z => ?_
    rw [← ENNReal.ofReal_mul (by positivity), norm_mul]
    congr 1
    ring
  rw [← h1, h3, ← lintegral_one_sub_div hX]
  calc ∫⁻ v in G '' A, 1 ≤ ∫⁻ v in G '' A,
        (ENNReal.ofReal (‖v‖ ^ 2 / X) + ENNReal.ofReal (1 - ‖v‖ ^ 2 / X)) := by
        refine lintegral_mono fun v => ?_
        rw [← ENNReal.ofReal_one]
        exact le_trans (ENNReal.ofReal_le_ofReal (by linarith)) ENNReal.ofReal_add_le
    _ = (∫⁻ v in G '' A, ENNReal.ofReal (‖v‖ ^ 2 / X)) +
        ∫⁻ v in G '' A, ENNReal.ofReal (1 - ‖v‖ ^ 2 / X) := lintegral_add_left (by fun_prop) _
    _ ≤ _ := by
        gcongr
        exact Measure.restrict_le_self

section CircleMeans

variable {k : ℂ → ℂ} {r R : ℝ}

private theorem sphere_subset_ball (hr0 : 0 < r) (hr1 : r < 1) :
    sphere (0 : ℂ) |r| ⊆ ball 0 1 := by
  rw [abs_of_pos hr0]
  exact sphere_subset_closedBall.trans (closedBall_subset_ball hr1)

private theorem norm_sq_neg_inv_pow_add {z a : ℂ} (hz : ‖z‖ = r) (n : ℕ) :
    ‖-(z ^ n)⁻¹ + a‖ ^ 2 = (r ^ (2 * n))⁻¹ +
      (‖a‖ ^ 2 + (-2 * (r ^ (2 * n))⁻¹) * (z ^ n * a).re) := by
  have h1 : Complex.normSq (z ^ n) = r ^ (2 * n) := by
    rw [Complex.normSq_eq_norm_sq, norm_pow, hz, ← pow_mul, mul_comm]
  have h2 : (-(z ^ n)⁻¹ * conj a).re = -((r ^ (2 * n))⁻¹ * (z ^ n * a).re) := by
    have h3 : -(z ^ n)⁻¹ * conj a = ((-(r ^ (2 * n))⁻¹ : ℝ) : ℂ) * conj (z ^ n * a) := by
      rw [Complex.inv_def, h1, map_mul]
      push_cast
      ring
    rw [h3, Complex.re_ofReal_mul, Complex.conj_re]
    ring
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, h2,
    Complex.normSq_neg, Complex.normSq_inv, h1]
  ring

/-- The principal part `-z⁻ⁿ` and a holomorphic function are orthogonal on circles about `0`. -/
private theorem circleAverage_neg_inv_pow_add (hk : DifferentiableOn ℂ k (ball 0 1)) (hr0 : 0 < r)
    (hr1 : r < 1) {n : ℕ} (hn : n ≠ 0) :
    circleAverage (fun z => ‖-(z ^ n)⁻¹ + k z‖ ^ 2) 0 r =
      (r ^ (2 * n))⁻¹ + circleAverage (fun z => ‖k z‖ ^ 2) 0 r := by
  have hkc : ContinuousOn k (sphere 0 |r|) := hk.continuousOn.mono (sphere_subset_ball hr0 hr1)
  have hu : ContinuousOn (fun z => ‖k z‖ ^ 2) (sphere 0 |r|) := hkc.norm.pow 2
  have hp : ContinuousOn (fun z : ℂ => z ^ n * k z) (sphere 0 |r|) :=
    (continuous_pow n).continuousOn.mul hkc
  have hv : ContinuousOn (fun z => (z ^ n * k z).re) (sphere 0 |r|) :=
    Complex.continuous_re.comp_continuousOn hp
  have h0 : circleAverage (fun z => (z ^ n * k z).re) 0 r = 0 := by
    have h1 := Complex.reCLM.circleAverage_comp_comm hp.circleIntegrable'
    rw [circleAverage_pow_mul hk hr0 hr1 hn, map_zero] at h1
    exact h1
  have hEq : EqOn (fun z => ‖-(z ^ n)⁻¹ + k z‖ ^ 2) (fun z => (r ^ (2 * n))⁻¹ +
      (‖k z‖ ^ 2 + (-2 * (r ^ (2 * n))⁻¹) * (z ^ n * k z).re)) (sphere 0 |r|) := by
    intro z hz
    have hz' : ‖z‖ = r := by rwa [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hz
    exact norm_sq_neg_inv_pow_add hz' n
  rw [circleAverage_congr_sphere hEq, circleAverage_affine hu hv, h0, mul_zero, add_zero]

private theorem norm_sq_add_le_circleAverage (hk : DifferentiableOn ℂ k (ball 0 1)) (hr0 : 0 < r)
    (hr1 : r < 1) :
    ‖k 0‖ ^ 2 + ‖deriv k 0‖ ^ 2 * r ^ 2 ≤ circleAverage (fun z => ‖k z‖ ^ 2) 0 r := by
  have h1 := sum_le_hasSum (Finset.range 2) (fun n _ => by positivity)
    (hasSum_circleAverage_norm_sq hk hr0 hr1)
  simpa [Finset.sum_range_succ, taylorCoeff] using h1

private theorem intervalIntegrable_of_pos (hr : 0 < r) (hrR : r ≤ R) {F : ℝ → ℝ}
    (hF : ∀ x, 0 < x → ContinuousAt F x) : IntervalIntegrable F volume r R := by
  refine ContinuousOn.intervalIntegrable fun x hx => ?_
  rw [uIcc_of_le hrR] at hx
  exact (hF x (hr.trans_le hx.1)).continuousWithinAt

private theorem integral_lower (hr : 0 < r) (hrR : r ≤ R) (b₁ b₂ : ℝ) :
    ∫ x in r..R, (2 * π * (x ^ 3)⁻¹ + (2 * π * b₁ * x + 2 * π * b₂ * x ^ 3)) =
      π * ((r ^ 2)⁻¹ - (R ^ 2)⁻¹) + π * b₁ * (R ^ 2 - r ^ 2) + π * b₂ / 2 * (R ^ 4 - r ^ 4) := by
  have h : ∀ x ∈ uIcc r R, HasDerivAt
      (fun x => -(π * (x ^ 2)⁻¹) + (π * b₁ * x ^ 2 + π * b₂ / 2 * x ^ 4))
      (2 * π * (x ^ 3)⁻¹ + (2 * π * b₁ * x + 2 * π * b₂ * x ^ 3)) x := by
    intro x hx
    rw [uIcc_of_le hrR] at hx
    have hx0 : x ≠ 0 := (hr.trans_le hx.1).ne'
    have h1 : HasDerivAt (fun x : ℝ => -(π * (x ^ 2)⁻¹)) (2 * π * (x ^ 3)⁻¹) x := by
      refine ((((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx0)).const_mul π).neg).congr_deriv ?_
      field_simp
      norm_num
      ring
    have h2 : HasDerivAt (fun x : ℝ => π * b₁ * x ^ 2) (2 * π * b₁ * x) x := by
      refine ((hasDerivAt_pow 2 x).const_mul (π * b₁)).congr_deriv ?_
      norm_num
      ring
    have h3 : HasDerivAt (fun x : ℝ => π * b₂ / 2 * x ^ 4) (2 * π * b₂ * x ^ 3) x := by
      refine ((hasDerivAt_pow 4 x).const_mul (π * b₂ / 2)).congr_deriv ?_
      norm_num
      ring
    exact h1.add (h2.add h3)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (intervalIntegrable_of_pos hr hrR ?_)]
  · ring
  · intro x hx
    have : x ^ 3 ≠ 0 := by positivity
    fun_prop (disch := assumption)

private theorem integral_upper (hr : 0 < r) (hrR : r ≤ R) (C : ℝ) :
    ∫ x in r..R, (2 * π * r ^ 2 * (x ^ 5)⁻¹ + 2 * π * r ^ 2 * C * x) =
      π / 2 * r ^ 2 * ((r ^ 4)⁻¹ - (R ^ 4)⁻¹) + π * C * r ^ 2 * (R ^ 2 - r ^ 2) := by
  have h : ∀ x ∈ uIcc r R, HasDerivAt
      (fun x => -(π / 2 * r ^ 2 * (x ^ 4)⁻¹) + π * C * r ^ 2 * x ^ 2)
      (2 * π * r ^ 2 * (x ^ 5)⁻¹ + 2 * π * r ^ 2 * C * x) x := by
    intro x hx
    rw [uIcc_of_le hrR] at hx
    have hx0 : x ≠ 0 := (hr.trans_le hx.1).ne'
    have h1 : HasDerivAt (fun x : ℝ => -(π / 2 * r ^ 2 * (x ^ 4)⁻¹))
        (2 * π * r ^ 2 * (x ^ 5)⁻¹) x := by
      refine ((((hasDerivAt_pow 4 x).inv (pow_ne_zero 4 hx0)).const_mul
        (π / 2 * r ^ 2)).neg).congr_deriv ?_
      field_simp
      norm_num
    have h2 : HasDerivAt (fun x : ℝ => π * C * r ^ 2 * x ^ 2) (2 * π * r ^ 2 * C * x) x := by
      refine ((hasDerivAt_pow 2 x).const_mul (π * C * r ^ 2)).congr_deriv ?_
      norm_num
      ring
    exact h1.add h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (intervalIntegrable_of_pos hr hrR ?_)]
  · ring
  · intro x hx
    have : x ^ 5 ≠ 0 := by positivity
    fun_prop (disch := assumption)

private theorem lintegral_Ioo_ofReal {F : ℝ → ℝ} (hrR : r ≤ R) (hF : ∀ x ∈ Ioo r R, 0 ≤ F x)
    (hi : IntervalIntegrable F volume r R) :
    ∫⁻ x in Ioo r R, ENNReal.ofReal (F x) = ENNReal.ofReal (∫ x in r..R, F x) := by
  rw [intervalIntegral.integral_of_le hrR, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hrR).mp hi
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx => hF x hx

/-- A lower bound for an area integral over an annulus. -/
private theorem le_lintegral_annulus (hk : DifferentiableOn ℂ k (ball 0 1)) (hr : 0 < r)
    (hrR : r < R) (hR : R < 1) :
    ENNReal.ofReal (π * ((r ^ 2)⁻¹ - (R ^ 2)⁻¹) + π * ‖k 0‖ ^ 2 * (R ^ 2 - r ^ 2) +
      π * ‖deriv k 0‖ ^ 2 / 2 * (R ^ 4 - r ^ 4)) ≤
      ∫⁻ z in {z : ℂ | ‖z‖ ∈ Ioo r R}, ENNReal.ofReal (‖-(z ^ 2)⁻¹ + k z‖ ^ 2) := by
  have hT0 : Ioo r R ⊆ Ioi 0 := fun x hx => hr.trans hx.1
  have hcont : ContinuousOn (fun z : ℂ => ‖-(z ^ 2)⁻¹ + k z‖ ^ 2) {z | ‖z‖ ∈ Ioo r R} := by
    refine ((((continuous_pow 2).continuousOn.inv₀ fun z hz => ?_).neg.add
      (hk.continuousOn.mono fun z hz => ?_)).norm).pow 2
    · exact pow_ne_zero 2 (norm_pos_iff.mp (hr.trans hz.1))
    · simpa using hz.2.trans hR
  have h1 := lintegral_norm_mem_eq measurableSet_Ioo hT0 hcont (fun z _ => by positivity)
    (w := fun _ => 1) measurable_const (fun _ _ => zero_le_one)
  simp only [one_mul, mul_one] at h1
  rw [h1, ← integral_lower hr hrR.le, ← lintegral_Ioo_ofReal hrR.le]
  · refine setLIntegral_mono' measurableSet_Ioo fun x hx => ENNReal.ofReal_le_ofReal ?_
    have hx0 : 0 < x := hT0 hx
    rw [circleAverage_neg_inv_pow_add hk hx0 (hx.2.trans hR) two_ne_zero]
    calc 2 * π * (x ^ 3)⁻¹ + (2 * π * ‖k 0‖ ^ 2 * x + 2 * π * ‖deriv k 0‖ ^ 2 * x ^ 3) =
        2 * π * x * ((x ^ (2 * 2))⁻¹ + (‖k 0‖ ^ 2 + ‖deriv k 0‖ ^ 2 * x ^ 2)) := by
          field_simp
          ring
      _ ≤ _ := by
          gcongr
          exact norm_sq_add_le_circleAverage hk hx0 (hx.2.trans hR)
  · intro x hx
    have hx0 : 0 < x := hT0 hx
    positivity
  · refine intervalIntegrable_of_pos hr hrR.le fun x hx => ?_
    have : x ^ 3 ≠ 0 := by positivity
    fun_prop (disch := assumption)

/-- An upper bound for an area integral over an annulus. -/
private theorem lintegral_annulus_le (hk : DifferentiableOn ℂ k (ball 0 1)) (hr : 0 < r)
    (hrR : r < R) (hR : R < 1) {C : ℝ} (hC : ∀ z ∈ closedBall (0 : ℂ) R, ‖k z‖ ^ 2 ≤ C) :
    ∫⁻ z in {z : ℂ | ‖z‖ ∈ Ioo r R}, ENNReal.ofReal (r ^ 2 * ‖-(z ^ 3)⁻¹ + k z‖ ^ 2) ≤
      ENNReal.ofReal (π / 2 * r ^ 2 * ((r ^ 4)⁻¹ - (R ^ 4)⁻¹) +
        π * C * r ^ 2 * (R ^ 2 - r ^ 2)) := by
  have hT0 : Ioo r R ⊆ Ioi 0 := fun x hx => hr.trans hx.1
  have hC0 : 0 ≤ C := (sq_nonneg _).trans (hC 0 (by simp [(hr.trans hrR).le]))
  have hcont : ContinuousOn (fun z : ℂ => ‖-(z ^ 3)⁻¹ + k z‖ ^ 2) {z | ‖z‖ ∈ Ioo r R} := by
    refine ((((continuous_pow 3).continuousOn.inv₀ fun z hz => ?_).neg.add
      (hk.continuousOn.mono fun z hz => ?_)).norm).pow 2
    · exact pow_ne_zero 3 (norm_pos_iff.mp (hr.trans hz.1))
    · simpa using hz.2.trans hR
  rw [lintegral_norm_mem_eq measurableSet_Ioo hT0 hcont (fun z _ => by positivity)
    (w := fun _ => r ^ 2) measurable_const (fun _ _ => by positivity),
    ← integral_upper hr hrR.le, ← lintegral_Ioo_ofReal hrR.le]
  · refine setLIntegral_mono' measurableSet_Ioo fun x hx => ENNReal.ofReal_le_ofReal ?_
    have hx0 : 0 < x := hT0 hx
    have hx1 : x < 1 := hx.2.trans hR
    have h2 : circleAverage (fun z => ‖k z‖ ^ 2) 0 x ≤ C := by
      refine circleAverage_mono_on_of_le_circle ?_ fun z hz => hC z ?_
      · exact ((hk.continuousOn.mono (sphere_subset_ball hx0 hx1)).norm.pow 2).circleIntegrable'
      · rw [abs_of_pos hx0] at hz
        exact closedBall_subset_closedBall hx.2.le (sphere_subset_closedBall hz)
    rw [circleAverage_neg_inv_pow_add hk hx0 hx1 three_ne_zero]
    calc _ ≤ 2 * π * x * r ^ 2 * ((x ^ (2 * 3))⁻¹ + C) := by gcongr
      _ = _ := by field_simp
  · intro x hx
    have hx0 : 0 < x := hT0 hx
    positivity
  · refine intervalIntegrable_of_pos hr hrR.le fun x hx => ?_
    have : x ^ 5 ≠ 0 := by positivity
    fun_prop (disch := assumption)

end CircleMeans

/-- The area estimate for the annulus `r < |z| < R`. -/
private theorem area_annulus {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hinj : InjOn (fun z => z⁻¹ + z * h z) (ball 0 1 \ {0})) {r R C : ℝ} (hr : 0 < r) (hrR : r < R)
    (hR : R < 1) (hC : ∀ z ∈ closedBall (0 : ℂ) R,
      ‖deriv h z + z * h z * (h z + z * deriv h z)‖ ^ 2 ≤ C) :
    ‖h 0‖ ^ 2 * (R ^ 2 - r ^ 2) + 2 * ‖deriv h 0‖ ^ 2 * (R ^ 4 - r ^ 4) ≤
      (R ^ 2)⁻¹ + C * r ^ 2 * R ^ 2 := by
  have hR0 : 0 < R := hr.trans hrR
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hdh : DifferentiableOn ℂ (deriv h) (ball 0 1) := hh.deriv isOpen_ball
  -- the derivative of `z h(z)`, and the regular part of the product of the function and its
  -- derivative
  set H : ℂ → ℂ := fun z => h z + z * deriv h z with hH
  set E : ℂ → ℂ := fun z => deriv h z + z * h z * (h z + z * deriv h z) with hE
  have hHd : DifferentiableOn ℂ H (ball 0 1) := hh.add (differentiableOn_id.mul hdh)
  have hEd : DifferentiableOn ℂ E (ball 0 1) := hdh.add ((differentiableOn_id.mul hh).mul hHd)
  have hC0 : 0 ≤ C := (sq_nonneg _).trans (hC 0 (by simp [hR0.le]))
  have hA : MeasurableSet {z : ℂ | ‖z‖ ∈ Ioo r R} := measurable_norm measurableSet_Ioo
  have hAne : ∀ z : ℂ, ‖z‖ ∈ Ioo r R → z ≠ 0 := fun z hz => norm_pos_iff.mp (hr.trans hz.1)
  have hAball : ∀ z : ℂ, ‖z‖ ∈ Ioo r R → z ∈ ball (0 : ℂ) 1 := fun z hz => by
    simpa using hz.2.trans hR
  have hG : ∀ z ∈ {z : ℂ | ‖z‖ ∈ Ioo r R},
      HasDerivAt (fun z => z⁻¹ + z * h z) (-(z ^ 2)⁻¹ + H z) z := by
    intro z hz
    have h1 := (hh.differentiableAt (isOpen_ball.mem_nhds (hAball z hz))).hasDerivAt
    refine ((hasDerivAt_inv (hAne z hz)).add ((hasDerivAt_id z).mul h1)).congr_deriv ?_
    simp [hH]
  have hAsub : {z : ℂ | ‖z‖ ∈ Ioo r R} ⊆ ball 0 1 \ {0} := fun z hz => ⟨hAball z hz, hAne z hz⟩
  have key := lintegral_norm_deriv_sq_le hA hG (hinj.mono hAsub) (X := (r ^ 2)⁻¹) (by positivity)
  have hL := le_lintegral_annulus hHd hr hrR hR
  have hU : ∫⁻ z in {z : ℂ | ‖z‖ ∈ Ioo r R}, ENNReal.ofReal
      (‖(z⁻¹ + z * h z) * (-(z ^ 2)⁻¹ + H z)‖ ^ 2 / (r ^ 2)⁻¹) ≤
      ENNReal.ofReal (π / 2 * r ^ 2 * ((r ^ 4)⁻¹ - (R ^ 4)⁻¹) +
        π * C * r ^ 2 * (R ^ 2 - r ^ 2)) := by
    refine le_trans (le_of_eq (setLIntegral_congr_fun hA fun z hz => ?_))
      (lintegral_annulus_le hEd hr hrR hR hC)
    have hz0 := hAne z hz
    have hprod : (z⁻¹ + z * h z) * (-(z ^ 2)⁻¹ + H z) = -(z ^ 3)⁻¹ + E z := by
      simp only [hH, hE]
      field_simp
      ring
    rw [hprod, div_inv_eq_mul, mul_comm]
  have hH0 : H 0 = h 0 := by simp [hH]
  have hH1 : deriv H 0 = 2 * deriv h 0 := by
    have h1 := (hh.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
    have h2 := (hdh.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
    refine ((h1.add ((hasDerivAt_id (0 : ℂ)).mul h2)).congr_deriv ?_).deriv
    simp only [one_mul, id_eq, zero_mul, add_zero]
    ring
  have h4 : 0 ≤ R ^ 4 - r ^ 4 := sub_nonneg.mpr (pow_le_pow_left₀ hr.le hrR.le 4)
  have h2 : 0 ≤ R ^ 2 - r ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hr.le hrR.le 2)
  have h4' : 0 ≤ (r ^ 4)⁻¹ - (R ^ 4)⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ (by positivity) (sub_nonneg.mp h4))
  have key2 := (hL.trans key).trans (add_le_add_left hU _)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), hH0, hH1, norm_mul, Complex.norm_ofNat] at key2
  have h6 : π / 2 * r ^ 2 * (r ^ 4)⁻¹ = π / 2 * (r ^ 2)⁻¹ := by field_simp
  have h7 : 0 ≤ π / 2 * r ^ 2 * (R ^ 4)⁻¹ := by positivity
  have h8 : 0 ≤ π * C * r ^ 2 * r ^ 2 := by positivity
  have h9 : π * (‖h 0‖ ^ 2 * (R ^ 2 - r ^ 2) + 2 * ‖deriv h 0‖ ^ 2 * (R ^ 4 - r ^ 4)) ≤
      π * ((R ^ 2)⁻¹ + C * r ^ 2 * R ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left h9 pi_pos

/-- For `h` holomorphic on the disc, `1/z + z h(z)` injective off `0`: `|h 0|² + 2 |h' 0|² ≤ 1`. -/
theorem norm_sq_add_two_mul_norm_deriv_sq_le_one {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1))
    (hinj : InjOn (fun z => z⁻¹ + z * h z) (ball 0 1 \ {0})) :
    ‖h 0‖ ^ 2 + 2 * ‖deriv h 0‖ ^ 2 ≤ 1 := by
  have hdh : DifferentiableOn ℂ (deriv h) (ball 0 1) := hh.deriv isOpen_ball
  -- the inner radius tends to `0`
  have h1 : ∀ R ∈ Ioo (0 : ℝ) 1,
      ‖h 0‖ ^ 2 * R ^ 2 + 2 * ‖deriv h 0‖ ^ 2 * R ^ 4 ≤ (R ^ 2)⁻¹ := by
    intro R hR
    have hcont : ContinuousOn (fun z => ‖deriv h z + z * h z * (h z + z * deriv h z)‖ ^ 2)
        (closedBall 0 R) := by
      have hsub : closedBall (0 : ℂ) R ⊆ ball 0 1 := closedBall_subset_ball hR.2
      have h2 := hh.continuousOn.mono hsub
      have h3 := hdh.continuousOn.mono hsub
      fun_prop
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont
    have h5 : Tendsto (fun r : ℝ => ‖h 0‖ ^ 2 * (R ^ 2 - r ^ 2) +
        2 * ‖deriv h 0‖ ^ 2 * (R ^ 4 - r ^ 4)) (𝓝[>] 0)
        (𝓝 (‖h 0‖ ^ 2 * (R ^ 2 - 0 ^ 2) + 2 * ‖deriv h 0‖ ^ 2 * (R ^ 4 - 0 ^ 4))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have h6 : Tendsto (fun r : ℝ => (R ^ 2)⁻¹ + C * r ^ 2 * R ^ 2) (𝓝[>] 0)
        (𝓝 ((R ^ 2)⁻¹ + C * 0 ^ 2 * R ^ 2)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have h7 := le_of_tendsto_of_tendsto h5 h6
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hR.1) fun r hr =>
        area_annulus hh hinj hr.1 hr.2 hR.2 fun z hz => (le_abs_self _).trans (hC z hz))
    simpa using h7
  -- the outer radius tends to `1`
  have h8 : Tendsto (fun R : ℝ => ‖h 0‖ ^ 2 * R ^ 2 + 2 * ‖deriv h 0‖ ^ 2 * R ^ 4) (𝓝[<] 1)
      (𝓝 (‖h 0‖ ^ 2 * 1 ^ 2 + 2 * ‖deriv h 0‖ ^ 2 * 1 ^ 4)) :=
    (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
  have h9 : Tendsto (fun R : ℝ => (R ^ 2)⁻¹) (𝓝[<] 1) (𝓝 (1 ^ 2)⁻¹) :=
    (ContinuousAt.tendsto (by fun_prop (disch := norm_num))).mono_left nhdsWithin_le_nhds
  have h10 := le_of_tendsto_of_tendsto h8 h9
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) h1)
  simpa using h10

end MathlibExt.Analysis.Complex.AreaTheoremTwoCoefficients
