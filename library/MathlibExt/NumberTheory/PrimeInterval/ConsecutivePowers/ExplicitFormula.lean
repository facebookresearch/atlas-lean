/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PerronKernel
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.ZetaZeros
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ZetaBasics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Analysis.Ramanujan.Part1Ch7Entry1Powersum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A smoothed explicit formula for Chebyshev's function

For `δ > 0` and `k : ℕ`, `splineWeight δ k` is the `(k + 1)`-fold convolution of the indicator
of `[0, δ]`: a nonnegative function supported on `[0, (k + 1) δ]`. Its two-sided Laplace transform
is `splineTransform δ k s = (δ E₁(s δ)) ^ (k + 1)`, where `E₁(u) = (e ^ u - 1) / u` is the entire
function `PerronKernel.E1`. The smoothed Chebyshev sum
`smoothedPsi x δ k = ∑ Λ(n) splineWeight δ k (log n - log x)` weighs the integers of
`[x, x e ^ ((k + 1) δ)]`, and `smoothKernel x δ k s = x ^ s splineTransform δ k s`.

Main results:

* `integral_splineWeight_mul_exp`: the Laplace transform of `splineWeight δ k`;
* `splineWeight_eq_inversion`: its inversion on a vertical line, for `k ≥ 1`;
* `smoothedPsi_eq_integral`: `smoothedPsi` as a vertical integral of `-ζ'/ζ · Φ` on `Re s = 2`;
* `zeta_zero_count_window`: the zeros of `ζ` with positive real part and ordinate within `1 / 2`
  of `t`, counted with multiplicity, number at most `15 log (|t| + 2) + 50`;
* `summable_zeroTerms`: the sum of `m(ρ) ‖Φ(ρ)‖` over the zeros converges.
-/

@[expose] public section

namespace MetaMathlibExt

/-! ### The weight and its transform -/

/-- `splineWeight δ k` is the `(k + 1)`-fold convolution of the indicator function of `[0, δ]`. -/
noncomputable def splineWeight (δ : ℝ) : ℕ → ℝ → ℝ
  | 0 => Set.indicator (Set.Icc 0 δ) 1
  | k + 1 => fun v => ∫ u in (0 : ℝ)..δ, splineWeight δ k (v - u)

/-- The function `(δ E₁(s δ)) ^ (k + 1)`, where `E₁(u) = ∫₀¹ e ^ (t u) dt`. For `δ > 0` it is the
two-sided Laplace transform of `splineWeight δ k`. -/
noncomputable def splineTransform (δ : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  ((δ : ℂ) * PerronKernel.E1 (s * δ)) ^ (k + 1)

/-- The kernel `Φ(s) = x ^ s splineTransform δ k s` of the smoothed explicit formula. -/
noncomputable def smoothKernel (x δ : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s * splineTransform δ k s

/-- The smoothed Chebyshev sum `∑ Λ(n) splineWeight δ k (log n - log x)`. -/
noncomputable def smoothedPsi (x δ : ℝ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * splineWeight δ k (Real.log n - Real.log x)

/-- The integrand `-ζ'(s)/ζ(s) · Φ(s)` of the smoothed explicit formula. -/
noncomputable def smoothIntegrand (x δ : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  -(deriv riemannZeta s / riemannZeta s) * smoothKernel x δ k s

/-- The zeros of the Riemann zeta function with positive real part. -/
def positiveReZetaZeros : Set ℂ := {z | riemannZeta z = 0 ∧ 0 < z.re}

/-- `‖E₁(u)‖ ≤ e ^ max 0 (Re u)`. -/
private theorem norm_E1_le (u : ℂ) : ‖PerronKernel.E1 u‖ ≤ Real.exp (max 0 u.re) := by
  unfold PerronKernel.E1
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ => Complex.exp (t * u)) (C := Real.exp (max 0 u.re)) ?_
  · simpa using h
  · intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [Complex.norm_exp, Complex.re_ofReal_mul]
    apply Real.exp_le_exp.mpr
    rcases le_total 0 u.re with h | h
    · calc t * u.re ≤ 1 * u.re := by gcongr; exact ht.2
        _ ≤ max 0 u.re := by simp
    · calc t * u.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1.le h
        _ ≤ max 0 u.re := le_max_left _ _

/-- For `u ≠ 0`, `‖E₁(u)‖ ≤ (e ^ (Re u) + 1) / ‖u‖`. -/
private theorem norm_E1_le_div {u : ℂ} (hu : u ≠ 0) :
    ‖PerronKernel.E1 u‖ ≤ (Real.exp u.re + 1) / ‖u‖ := by
  rw [PerronKernel.E1_eq_div u hu, norm_div]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp, norm_one]

/-- `‖splineTransform δ k s‖ ≤ (δ e ^ max 0 (δ Re s)) ^ (k + 1)` for `δ ≥ 0`. -/
theorem norm_splineTransform_le {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) (s : ℂ) :
    ‖splineTransform δ k s‖ ≤ (δ * Real.exp (max 0 (s.re * δ))) ^ (k + 1) := by
  unfold splineTransform
  rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ]
  gcongr
  have h := norm_E1_le (s * δ)
  rwa [Complex.re_mul_ofReal] at h

/-- `‖splineTransform δ k s‖ ≤ ((e ^ (δ Re s) + 1) / ‖s‖) ^ (k + 1)` for `δ > 0` and `s ≠ 0`. -/
theorem norm_splineTransform_le_div {δ : ℝ} (hδ : 0 < δ) (k : ℕ) {s : ℂ} (hs : s ≠ 0) :
    ‖splineTransform δ k s‖ ≤ ((Real.exp (s.re * δ) + 1) / ‖s‖) ^ (k + 1) := by
  unfold splineTransform
  rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  gcongr
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hu : s * (δ : ℂ) ≠ 0 := mul_ne_zero hs hδ'
  have h := norm_E1_le_div hu
  rw [Complex.re_mul_ofReal, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at h
  have hs' : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  calc δ * ‖PerronKernel.E1 (s * δ)‖ ≤ δ * ((Real.exp (s.re * δ) + 1) / (‖s‖ * δ)) := by
        gcongr
    _ = (Real.exp (s.re * δ) + 1) / ‖s‖ := by field_simp

/-- `splineTransform δ k 1 = (e ^ δ - 1) ^ (k + 1)` for `δ > 0`. -/
private theorem splineTransform_one {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    splineTransform δ k 1 = ((Real.exp δ - 1 : ℝ) : ℂ) ^ (k + 1) := by
  unfold splineTransform
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hu : (1 : ℂ) * δ ≠ 0 := by rw [one_mul]; exact hδ'
  rw [PerronKernel.E1_eq_div _ hu, one_mul, mul_comm, div_mul_cancel₀ _ hδ',
    Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one]

/-- For `δ > 0`, `Φ(1) = x (e ^ δ - 1) ^ (k + 1)`. -/
theorem smoothKernel_one {x δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    smoothKernel x δ k 1 = ((x * (Real.exp δ - 1) ^ (k + 1) : ℝ) : ℂ) := by
  unfold smoothKernel
  rw [splineTransform_one hδ, Complex.cpow_one]
  push_cast
  ring

/-- For `x > 0`, `δ > 0` and `s ≠ 0`, `‖Φ(s)‖` is at most `x ^ (Re s)` times the smaller of the
two bounds for the transform. -/
theorem norm_smoothKernel_le {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (k : ℕ) {s : ℂ} (hs : s ≠ 0) :
    ‖smoothKernel x δ k s‖ ≤ x ^ s.re * min ((δ * Real.exp (max 0 (s.re * δ))) ^ (k + 1))
      (((Real.exp (s.re * δ) + 1) / ‖s‖) ^ (k + 1)) := by
  unfold smoothKernel
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  exact mul_le_mul_of_nonneg_left (le_min (norm_splineTransform_le hδ.le k s)
    (norm_splineTransform_le_div hδ k hs)) (Real.rpow_nonneg hx.le _)

/-- For `x > 0`, `δ > 0` and `0 < Re s ≤ 1`,
`‖Φ(s)‖ ≤ x ^ (Re s) (min (δ e ^ δ) ((e ^ δ + 1) / ‖s‖)) ^ (k + 1)`. -/
theorem norm_smoothKernel_le_of_mem_strip {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (k : ℕ) {s : ℂ}
    (h0 : 0 < s.re) (h1 : s.re ≤ 1) :
    ‖smoothKernel x δ k s‖ ≤
      x ^ s.re * min (δ * Real.exp δ) ((Real.exp δ + 1) / ‖s‖) ^ (k + 1) := by
  have hs : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; exact lt_irrefl _ h0
  refine (norm_smoothKernel_le hx hδ k hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.le _)
  have h3 : s.re * δ ≤ δ := by nlinarith
  have hm : max 0 (s.re * δ) ≤ δ := max_le hδ.le h3
  have hA : (δ * Real.exp (max 0 (s.re * δ))) ^ (k + 1) ≤ (δ * Real.exp δ) ^ (k + 1) := by
    gcongr
  have hB : ((Real.exp (s.re * δ) + 1) / ‖s‖) ^ (k + 1) ≤
      ((Real.exp δ + 1) / ‖s‖) ^ (k + 1) := by
    gcongr
  rcases le_total (δ * Real.exp δ) ((Real.exp δ + 1) / ‖s‖) with hab | hab
  · rw [min_eq_left hab]
    exact (min_le_left _ _).trans hA
  · rw [min_eq_right hab]
    exact (min_le_right _ _).trans hB

/-- `splineWeight δ k` is nonnegative for `δ ≥ 0`. -/
theorem splineWeight_nonneg {δ : ℝ} (hδ : 0 ≤ δ) : ∀ (k : ℕ) (v : ℝ), 0 ≤ splineWeight δ k v
  | 0, v => by
    simp only [splineWeight]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) v
  | k + 1, v => by
    simp only [splineWeight]
    exact intervalIntegral.integral_nonneg hδ fun u _ => splineWeight_nonneg hδ k (v - u)

/-- `splineWeight δ k` is at most `δ ^ k` for `δ ≥ 0`. -/
theorem splineWeight_le {δ : ℝ} (hδ : 0 ≤ δ) : ∀ (k : ℕ) (v : ℝ), splineWeight δ k v ≤ δ ^ k
  | 0, v => by
    simp only [splineWeight, pow_zero]
    by_cases h : v ∈ Set.Icc 0 δ <;> simp [Set.indicator, h]
  | k + 1, v => by
    simp only [splineWeight]
    by_cases hi : IntervalIntegrable (fun u => splineWeight δ k (v - u)) MeasureTheory.volume 0 δ
    · calc ∫ u in (0 : ℝ)..δ, splineWeight δ k (v - u) ≤ ∫ _ in (0 : ℝ)..δ, δ ^ k :=
            intervalIntegral.integral_mono_on hδ hi intervalIntegrable_const
              (fun u _ => splineWeight_le hδ k (v - u))
        _ = δ ^ (k + 1) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    · rw [intervalIntegral.integral_undef hi]
      positivity

/-- `splineWeight δ k` vanishes outside `[0, (k + 1) δ]` for `δ ≥ 0`. -/
theorem splineWeight_eq_zero {δ : ℝ} (hδ : 0 ≤ δ) : ∀ (k : ℕ) {v : ℝ},
    v ∉ Set.Icc 0 ((k + 1) * δ) → splineWeight δ k v = 0
  | 0, v, hv => by
    simp only [splineWeight]
    exact Set.indicator_of_notMem (by simpa using hv) _
  | k + 1, v, hv => by
    simp only [splineWeight]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro u hu
    rw [Set.uIcc_of_le hδ] at hu
    apply splineWeight_eq_zero hδ k
    intro h
    apply hv
    have he : ((((k + 1 : ℕ) : ℝ) + 1) * δ) = ((k : ℝ) + 1) * δ + δ := by push_cast; ring
    rw [Set.mem_Icc, he]
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hu1, hu2⟩ := hu
    constructor <;> linarith

/-! ### Steps of the smoothed explicit formula -/

section Laplace

open MeasureTheory

/-- For `δ > 0`, `k ≥ 1` and real `c`, the transform is integrable on the line `Re s = c`. -/
theorem integrable_splineTransform_vertical {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    Integrable (fun t : ℝ => splineTransform δ k (c + t * Complex.I)) := by
  set B1 : ℝ := δ * Real.exp (max 0 (c * δ)) with hB1d
  set B2 : ℝ := Real.exp (c * δ) + 1 with hB2d
  have hB1 : 0 ≤ B1 := by positivity
  have hB2 : 0 ≤ B2 := by positivity
  have hcont : Continuous (fun t : ℝ => splineTransform δ k (c + t * Complex.I)) := by
    unfold splineTransform
    exact (continuous_const.mul (PerronKernel.E1_continuous.comp
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul
        continuous_const))).pow _
  refine ((integrable_inv_one_add_sq).const_mul (2 * (B1 ^ (k + 1) + B2 ^ (k + 1)))).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have hre : ((c : ℂ) + t * Complex.I).re = c := by simp
  have hP1 : 0 ≤ B1 ^ (k + 1) := pow_nonneg hB1 _
  have hP2 : 0 ≤ B2 ^ (k + 1) := pow_nonneg hB2 _
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  rcases le_or_gt |t| 1 with ht | ht
  · have h1 := norm_splineTransform_le hδ.le k (c + t * Complex.I)
    rw [hre] at h1
    have ht2 : t ^ 2 ≤ 1 := by
      have := abs_le.mp ht
      nlinarith
    have hn0 : 0 ≤ ‖splineTransform δ k (c + t * Complex.I)‖ := norm_nonneg _
    nlinarith
  · have hs : (c : ℂ) + t * Complex.I ≠ 0 := by
      intro h
      have him : t = 0 := by simpa using congrArg Complex.im h
      rw [him, abs_zero] at ht
      linarith
    have h2 := norm_splineTransform_le_div hδ k hs
    rw [hre] at h2
    have hn : |t| ≤ ‖(c : ℂ) + t * Complex.I‖ := by
      have := Complex.abs_im_le_norm ((c : ℂ) + t * Complex.I)
      simpa using this
    have ht0 : 0 < |t| := by linarith
    have h3 : (B2 / ‖(c : ℂ) + t * Complex.I‖) ^ (k + 1) ≤ (B2 / |t|) ^ (k + 1) := by
      gcongr
    have h4 : (B2 / |t|) ^ (k + 1) * t ^ 2 ≤ B2 ^ (k + 1) := by
      rw [div_pow, ← sq_abs t]
      have hk2 : |t| ^ 2 ≤ |t| ^ (k + 1) := pow_le_pow_right₀ ht.le (by omega)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hk2 hP2
    have h5 : ‖splineTransform δ k (c + t * Complex.I)‖ * t ^ 2 ≤ B2 ^ (k + 1) := by
      have := mul_le_mul_of_nonneg_right (h2.trans h3) (sq_nonneg t)
      linarith
    have h6 : ‖splineTransform δ k (c + t * Complex.I)‖ ≤ B2 ^ (k + 1) := by
      have h1t : 1 ≤ t ^ 2 := by
        have : 1 ≤ |t| ^ 2 := one_le_pow₀ ht.le
        rwa [sq_abs] at this
      nlinarith [norm_nonneg (splineTransform δ k (c + t * Complex.I))]
    nlinarith

/-- `splineWeight δ k` is measurable for `δ ≥ 0`. -/
private theorem measurable_splineWeight {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ k : ℕ, Measurable (splineWeight δ k)
  | 0 => by
    simp only [splineWeight]
    exact measurable_one.indicator measurableSet_Icc
  | k + 1 => by
    have hm := measurable_splineWeight hδ k
    have hg : StronglyMeasurable (fun p : ℝ × ℝ => splineWeight δ k (p.1 - p.2)) :=
      (hm.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
    have h := hg.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) δ))
    have he : splineWeight δ (k + 1) =
        fun v => ∫ u, splineWeight δ k (v - u) ∂(volume.restrict (Set.Ioc (0 : ℝ) δ)) := by
      funext v
      simp only [splineWeight]
      exact intervalIntegral.integral_of_le hδ
    rw [he]
    exact h.measurable

/-- For `δ ≥ 0`, `splineWeight δ (k + 1)` is continuous. -/
private theorem continuous_splineWeight_succ {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    Continuous (splineWeight δ (k + 1)) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (splineWeight δ k) volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := δ ^ k)).mono_fun'
      (measurable_splineWeight hδ k).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      change ‖splineWeight δ k x‖ ≤ δ ^ k
      rw [Real.norm_of_nonneg (splineWeight_nonneg hδ k x)]
      exact splineWeight_le hδ k x
  have hG : Continuous fun y => ∫ w in (0 : ℝ)..y, splineWeight δ k w :=
    intervalIntegral.continuous_primitive hint 0
  have he : splineWeight δ (k + 1) = fun v =>
      (∫ w in (0 : ℝ)..v, splineWeight δ k w) - ∫ w in (0 : ℝ)..(v - δ), splineWeight δ k w := by
    funext v
    simp only [splineWeight]
    rw [intervalIntegral.integral_comp_sub_left (fun w => splineWeight δ k w) v, sub_zero,
      intervalIntegral.integral_interval_sub_left (hint 0 v) (hint 0 (v - δ))]
  rw [he]
  exact hG.sub (hG.comp (continuous_id.sub continuous_const))

/-- `∫₀^δ e ^ (s u) du = δ E₁(s δ)` for `δ ≥ 0`. -/
private theorem integral_exp_mul_eq_E1 {δ : ℝ} (hδ : 0 ≤ δ) (s : ℂ) :
    ∫ u in (0 : ℝ)..δ, Complex.exp (s * u) = (δ : ℂ) * PerronKernel.E1 (s * δ) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [PerronKernel.E1_zero]
  rcases eq_or_lt_of_le hδ with rfl | hδ'
  · simp
  have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ'.ne'
  rw [integral_exp_mul_complex hs, PerronKernel.E1_eq_div _ (mul_ne_zero hs hδ0),
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

/-- The Laplace transform of `splineWeight δ 0`, the indicator of `[0, δ]`, is `δ E₁(s δ)`. -/
private theorem integral_splineWeight_zero_mul_exp {δ : ℝ} (hδ : 0 ≤ δ) (s : ℂ) :
    ∫ v : ℝ, (splineWeight δ 0 v : ℂ) * Complex.exp (s * v) =
      (δ : ℂ) * PerronKernel.E1 (s * δ) := by
  have h : (fun v : ℝ => (splineWeight δ 0 v : ℂ) * Complex.exp (s * v)) =
      Set.indicator (Set.Icc 0 δ) (fun v : ℝ => Complex.exp (s * v)) := by
    funext v
    simp only [splineWeight]
    by_cases hv : v ∈ Set.Icc 0 δ <;> simp [Set.indicator, hv]
  rw [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hδ, integral_exp_mul_eq_E1 hδ]

/-- The function `(v, u) ↦ 1_{(0, δ]}(u) splineWeight δ k (v - u) e ^ (s v)` is integrable on
`ℝ × ℝ`. -/
private theorem integrable_splineWeight_convolution {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) (s : ℂ) :
    Integrable (Function.uncurry fun v u : ℝ => Set.indicator (Set.Ioc 0 δ)
      (fun u => (splineWeight δ k (v - u) : ℂ) * Complex.exp (s * v)) u) (volume.prod volume) := by
  set C : ℝ := δ ^ k * Real.exp (‖s‖ * ((k + 2) * δ)) with hC
  have hC0 : 0 ≤ C := by positivity
  set f : ℝ → ℝ := Set.indicator (Set.Icc 0 ((k + 2) * δ)) (fun _ => C) with hf
  set h : ℝ → ℝ := Set.indicator (Set.Ioc 0 δ) (fun _ => (1 : ℝ)) with hh
  have hfi : Integrable f volume :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hhi : Integrable h volume :=
    ((continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc
  refine (hfi.mul_prod hhi).mono' ?_ (Filter.Eventually.of_forall ?_)
  · have hH : Measurable (fun p : ℝ × ℝ =>
        (splineWeight δ k (p.1 - p.2) : ℂ) * Complex.exp (s * p.1)) :=
      (Complex.measurable_ofReal.comp ((measurable_splineWeight hδ k).comp
        (measurable_fst.sub measurable_snd))).mul
        (Complex.measurable_exp.comp (measurable_const.mul
          (Complex.measurable_ofReal.comp measurable_fst)))
    have he : (Function.uncurry fun v u : ℝ => Set.indicator (Set.Ioc 0 δ)
        (fun u => (splineWeight δ k (v - u) : ℂ) * Complex.exp (s * v)) u) =
        Set.indicator (Prod.snd ⁻¹' Set.Ioc 0 δ) (fun p : ℝ × ℝ =>
          (splineWeight δ k (p.1 - p.2) : ℂ) * Complex.exp (s * p.1)) := by
      funext p
      by_cases hp : p.2 ∈ Set.Ioc 0 δ
      · rw [Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' Set.Ioc 0 δ from hp)]
        simp only [Function.uncurry]
        rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' Set.Ioc 0 δ from hp)]
        simp only [Function.uncurry]
        rw [Set.indicator_of_notMem hp]
    rw [he]
    exact (hH.indicator (measurableSet_Ioc.preimage measurable_snd)).aestronglyMeasurable
  · rintro ⟨v, u⟩
    have hf0 : 0 ≤ f v := Set.indicator_nonneg (fun _ _ => hC0) v
    simp only [Function.uncurry_apply_pair]
    by_cases hu : u ∈ Set.Ioc 0 δ
    · have hhu : h u = 1 := by rw [hh, Set.indicator_of_mem hu]
      rw [Set.indicator_of_mem hu, hhu, mul_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (splineWeight_nonneg hδ k _), Complex.norm_exp]
      by_cases hz : splineWeight δ k (v - u) = 0
      · rw [hz, zero_mul]
        exact hf0
      · have hmem : v - u ∈ Set.Icc 0 ((k + 1) * δ) := by
          by_contra hn
          exact hz (splineWeight_eq_zero hδ k hn)
        have hv : v ∈ Set.Icc 0 ((k + 2) * δ) := by
          obtain ⟨h1, h2⟩ := hmem
          obtain ⟨hu1, hu2⟩ := hu
          have he2 : ((k : ℝ) + 2) * δ = ((k : ℝ) + 1) * δ + δ := by ring
          rw [he2]
          constructor <;> linarith
        rw [hf, Set.indicator_of_mem hv]
        have hre : (s * (v : ℂ)).re ≤ ‖s‖ * ((k + 2) * δ) := by
          rw [Complex.re_mul_ofReal]
          have h1 : s.re ≤ ‖s‖ := Complex.re_le_norm s
          have hv0 : 0 ≤ v := hv.1
          calc s.re * v ≤ ‖s‖ * v := by gcongr
            _ ≤ ‖s‖ * ((k + 2) * δ) := by gcongr; exact hv.2
        exact mul_le_mul (splineWeight_le hδ k _) (Real.exp_le_exp.mpr hre) (by positivity)
          (by positivity)
    · rw [Set.indicator_of_notMem hu, norm_zero]
      exact mul_nonneg hf0 (Set.indicator_nonneg (fun _ _ => zero_le_one) u)

/-- Convolving with the indicator of `[0, δ]` multiplies the Laplace transform by `δ E₁(s δ)`. -/
private theorem integral_splineWeight_succ_mul_exp {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) (s : ℂ) :
    ∫ v : ℝ, (splineWeight δ (k + 1) v : ℂ) * Complex.exp (s * v) =
      (∫ v : ℝ, (splineWeight δ k v : ℂ) * Complex.exp (s * v)) *
        ((δ : ℂ) * PerronKernel.E1 (s * δ)) := by
  set F : ℝ → ℝ → ℂ := fun v u => Set.indicator (Set.Ioc 0 δ)
    (fun u => (splineWeight δ k (v - u) : ℂ) * Complex.exp (s * v)) u with hF
  have h1 : ∀ v : ℝ, (splineWeight δ (k + 1) v : ℂ) * Complex.exp (s * v) = ∫ u, F v u := by
    intro v
    simp only [hF, splineWeight]
    rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hδ,
      integral_mul_const, integral_complex_ofReal]
  have h3 : ∀ u : ℝ, ∫ v, F v u = Set.indicator (Set.Ioc 0 δ) (fun u =>
      (∫ w : ℝ, (splineWeight δ k w : ℂ) * Complex.exp (s * w)) * Complex.exp (s * u)) u := by
    intro u
    by_cases hu : u ∈ Set.Ioc 0 δ
    · simp only [hF, Set.indicator_of_mem hu]
      have ht := integral_add_right_eq_self (μ := volume)
        (fun v : ℝ => (splineWeight δ k (v - u) : ℂ) * Complex.exp (s * v)) u
      rw [← ht, ← integral_mul_const]
      congr 1
      funext w
      simp only [add_sub_cancel_right]
      push_cast
      rw [mul_add, Complex.exp_add]
      ring
    · simp [hF, Set.indicator_of_notMem hu]
  calc ∫ v : ℝ, (splineWeight δ (k + 1) v : ℂ) * Complex.exp (s * v)
      = ∫ v, ∫ u, F v u := by
        congr 1
        funext v
        exact h1 v
    _ = ∫ u, ∫ v, F v u := integral_integral_swap (integrable_splineWeight_convolution hδ k s)
    _ = ∫ u, Set.indicator (Set.Ioc 0 δ) (fun u =>
          (∫ w : ℝ, (splineWeight δ k w : ℂ) * Complex.exp (s * w)) * Complex.exp (s * u)) u := by
        congr 1
        funext u
        exact h3 u
    _ = _ := by
      rw [integral_indicator measurableSet_Ioc, integral_const_mul,
        ← intervalIntegral.integral_of_le hδ, integral_exp_mul_eq_E1 hδ]

/-- **Laplace transform of the weight.** For `δ > 0`, every `k` and every complex `s`,
`∫ splineWeight δ k v · e ^ (s v) dv = splineTransform δ k s`. -/
theorem integral_splineWeight_mul_exp {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (s : ℂ) :
    ∫ v : ℝ, (splineWeight δ k v : ℂ) * Complex.exp (s * v) = splineTransform δ k s := by
  induction k with
  | zero => rw [integral_splineWeight_zero_mul_exp hδ.le, splineTransform, zero_add, pow_one]
  | succ k ih =>
    rw [integral_splineWeight_succ_mul_exp hδ.le, ih, splineTransform, splineTransform]
    ring

open FourierTransform in
/-- The Fourier transform of `v ↦ splineWeight δ k v · e ^ (c v)` at `w` is the transform of the
weight at `c - 2π i w`. -/
private theorem fourier_splineWeight_mul_exp {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (c w : ℝ) :
    𝓕 (fun v : ℝ => (splineWeight δ k v : ℂ) * Complex.exp (c * v)) w =
      splineTransform δ k (c + (-2 * Real.pi * w : ℝ) * Complex.I) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_splineWeight_mul_exp hδ k]
  congr 1
  funext v
  rw [smul_eq_mul]
  have he : ((c : ℂ) + ((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * (v : ℂ) =
      (c : ℂ) * v + ((-2 * Real.pi * v * w : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_add]
  ring

/-- For `δ ≥ 0` and real `c`, `v ↦ splineWeight δ k v · e ^ (c v)` is integrable. -/
private theorem integrable_splineWeight_mul_exp {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) (c : ℝ) :
    Integrable (fun v : ℝ => (splineWeight δ k v : ℂ) * Complex.exp (c * v)) := by
  set C : ℝ := δ ^ k * Real.exp (|c| * ((k + 1) * δ)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hfi : Integrable (Set.indicator (Set.Icc 0 ((k + 1) * δ)) (fun _ => C)) volume :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hfi.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
  · exact ((Complex.measurable_ofReal.comp (measurable_splineWeight hδ k)).mul
      (Complex.measurable_exp.comp (measurable_const.mul
        Complex.measurable_ofReal))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (splineWeight_nonneg hδ k v),
      Complex.norm_exp]
    by_cases hv : v ∈ Set.Icc 0 ((k + 1) * δ)
    · rw [Set.indicator_of_mem hv]
      have hre : ((c : ℂ) * (v : ℂ)).re ≤ |c| * ((k + 1) * δ) := by
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
        calc c * v ≤ |c| * v := by gcongr; exacts [hv.1, le_abs_self c]
          _ ≤ |c| * ((k + 1) * δ) := by gcongr; exact hv.2
      exact mul_le_mul (splineWeight_le hδ k v) (Real.exp_le_exp.mpr hre) (by positivity)
        (by positivity)
    · rw [Set.indicator_of_notMem hv, splineWeight_eq_zero hδ k hv, zero_mul]

open FourierTransform in
/-- For `δ > 0`, `k ≥ 1` and real `c`, the Fourier transform of
`v ↦ splineWeight δ k v · e ^ (c v)` is integrable. -/
private theorem integrable_fourier_splineWeight_mul_exp {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k)
    (c : ℝ) : Integrable (𝓕 (fun v : ℝ => (splineWeight δ k v : ℂ) * Complex.exp (c * v))) := by
  have h := (integrable_splineTransform_vertical hδ hk c).comp_mul_left'
    (show (-2 * Real.pi) ≠ 0 by have := Real.pi_pos; nlinarith)
  refine h.congr (Filter.Eventually.of_forall fun w => ?_)
  simp only
  rw [fourier_splineWeight_mul_exp hδ k c w]

end Laplace

open FourierTransform in
/-- **Inversion on a vertical line.** For `δ > 0`, `k ≥ 1` and real `c`, `y`,
`splineWeight δ k y = (1 / 2π) ∫ splineTransform δ k (c + i t) e ^ (-(c + i t) y) dt`. -/
theorem splineWeight_eq_inversion {δ c y : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    (splineWeight δ k y : ℂ) = (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
      splineTransform δ k (c + t * Complex.I) * Complex.exp (-((c + t * Complex.I) * y)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hcont : Continuous (fun v : ℝ => (splineWeight δ (j + 1) v : ℂ) * Complex.exp (c * v)) :=
    (Complex.continuous_ofReal.comp (continuous_splineWeight_succ hδ.le j)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hinv := congrFun (hcont.fourierInv_fourier_eq (integrable_splineWeight_mul_exp hδ.le _ c)
    (integrable_fourier_splineWeight_mul_exp hδ hk c)) y
  set h : ℝ → ℂ := fun t =>
    splineTransform δ (j + 1) (c + t * Complex.I) * Complex.exp (-(t * y * Complex.I)) with hh
  have h1 : ∀ w : ℝ, Complex.exp (((-2 * Real.pi * w * -y : ℝ) : ℂ) * Complex.I) •
      𝓕 (fun v : ℝ => (splineWeight δ (j + 1) v : ℂ) * Complex.exp (c * v)) w =
      h (-2 * Real.pi * w) := by
    intro w
    rw [smul_eq_mul, fourier_splineWeight_mul_exp hδ _ c w, hh, mul_comm]
    congr 2
    push_cast
    ring
  have ha : |(-2 * Real.pi)⁻¹| = 1 / (2 * Real.pi) := by
    rw [abs_inv, abs_mul, abs_of_pos Real.pi_pos]
    norm_num
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  simp_rw [h1] at hinv
  rw [MeasureTheory.Measure.integral_comp_mul_left h (-2 * Real.pi), ha, Complex.real_smul] at hinv
  have h2 : ∫ t : ℝ, splineTransform δ (j + 1) (c + t * Complex.I) *
      Complex.exp (-((c + t * Complex.I) * y)) = Complex.exp (-(c * y)) * ∫ t, h t := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext t
    rw [hh, show -(((c : ℂ) + t * Complex.I) * y) = -(c * y) + -(t * y * Complex.I) by ring,
      Complex.exp_add]
    ring
  rw [h2]
  calc (splineWeight δ (j + 1) y : ℂ) = (splineWeight δ (j + 1) y : ℂ) * Complex.exp (c * y) *
        Complex.exp (-(c * y)) := by
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = _ := by
        rw [← hinv]
        push_cast
        ring

/-- The `n`-th term `Λ(n) T(2 + i t) e ^ (-(2 + i t) (log n - log x))` of the series behind
`smoothedPsi_eq_integral`, where `T = splineTransform δ k`. -/
private noncomputable def dirichletTerm (x δ : ℝ) (k n : ℕ) (t : ℝ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * (splineTransform δ k ((2 : ℝ) + t * Complex.I) *
    Complex.exp (-(((2 : ℝ) + t * Complex.I) * ((Real.log n - Real.log x : ℝ) : ℂ))))

/-- The norm of `dirichletTerm x δ k n t` is `Λ(n) e ^ (-2 (log n - log x)) ‖T(2 + i t)‖`. -/
private theorem norm_dirichletTerm (x δ : ℝ) (k n : ℕ) (t : ℝ) :
    ‖dirichletTerm x δ k n t‖ = ArithmeticFunction.vonMangoldt n *
      Real.exp (-2 * (Real.log n - Real.log x)) *
        ‖splineTransform δ k ((2 : ℝ) + t * Complex.I)‖ := by
  unfold dirichletTerm
  rw [norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_exp]
  have hre : (-(((2 : ℝ) + t * Complex.I) * ((Real.log n - Real.log x : ℝ) : ℂ))).re =
      -2 * (Real.log n - Real.log x) := by
    rw [Complex.neg_re, Complex.mul_re]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre]
  ring

/-- For `x > 0` and `n ≥ 1`, `e ^ (-2 (log n - log x)) = (x / n) ^ 2`. -/
private theorem exp_neg_two_mul_log_sub {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) :
    Real.exp (-2 * (Real.log n - Real.log x)) = (x / n) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [show -2 * (Real.log n - Real.log x) = Real.log ((x / n) ^ 2) by
    rw [Real.log_pow, Real.log_div hx.ne' hn0.ne']; push_cast; ring,
    Real.exp_log (by positivity)]

/-- For `x > 0`, `dirichletTerm x δ k n t = T(s) x ^ s (Λ(n) / n ^ s)` with `s = 2 + i t`, the last
factor being the `n`-th term of the L-series of `Λ`. -/
private theorem dirichletTerm_eq {x : ℝ} (hx : 0 < x) (δ : ℝ) (k n : ℕ) (t : ℝ) :
    dirichletTerm x δ k n t = splineTransform δ k ((2 : ℝ) + t * Complex.I) *
      (x : ℂ) ^ ((2 : ℝ) + t * Complex.I) *
        LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ))
          ((2 : ℝ) + t * Complex.I) n := by
  unfold dirichletTerm
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero hx', Complex.cpow_def_of_ne_zero hn',
    ← Complex.ofReal_log hx.le, ← Complex.natCast_log]
  rw [show -(((2 : ℝ) + t * Complex.I : ℂ) * ((Real.log n - Real.log x : ℝ) : ℂ)) =
      (Real.log x : ℂ) * ((2 : ℝ) + t * Complex.I) - (Real.log n : ℂ) * ((2 : ℝ) + t * Complex.I)
      by push_cast; ring, Complex.exp_sub]
  field_simp

/-- **The smoothed sum as a vertical integral.** For `x > 0`, `δ > 0` and `k ≥ 1`, the Dirichlet
series of `-ζ'/ζ` on `Re s = 2` and the inversion formula give
`smoothedPsi x δ k = (1 / 2π) ∫ -ζ'/ζ(2 + i t) Φ(2 + i t) dt`. -/
theorem smoothedPsi_eq_integral {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    (smoothedPsi x δ k : ℂ) =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, smoothIntegrand x δ k (2 + t * Complex.I) := by
  have hT := integrable_splineTransform_vertical hδ hk 2
  have hTc : Continuous (fun t : ℝ => splineTransform δ k ((2 : ℝ) + t * Complex.I)) := by
    unfold splineTransform
    exact (continuous_const.mul (PerronKernel.E1_continuous.comp
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul
        continuous_const))).pow _
  -- each term is an integral
  have hA : ∀ n : ℕ, ((ArithmeticFunction.vonMangoldt n *
      splineWeight δ k (Real.log n - Real.log x) : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, dirichletTerm x δ k n t := by
    intro n
    rw [Complex.ofReal_mul, splineWeight_eq_inversion (c := 2) hδ hk]
    unfold dirichletTerm
    rw [MeasureTheory.integral_const_mul]
    ring
  -- integrability and summability
  have hint : ∀ n : ℕ, MeasureTheory.Integrable (dirichletTerm x δ k n) := by
    intro n
    have hcont : Continuous (dirichletTerm x δ k n) := by
      unfold dirichletTerm
      exact continuous_const.mul (hTc.mul (Complex.continuous_exp.comp
        (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul
          continuous_const).neg)))
    refine (hT.norm.const_mul (ArithmeticFunction.vonMangoldt n *
      Real.exp (-2 * (Real.log n - Real.log x)))).mono' hcont.aestronglyMeasurable
      (MeasureTheory.ae_of_all _ fun t => ?_)
    rw [norm_dirichletTerm]
  have hnormint : ∀ n : ℕ, ∫ t : ℝ, ‖dirichletTerm x δ k n t‖ =
      ArithmeticFunction.vonMangoldt n * Real.exp (-2 * (Real.log n - Real.log x)) *
        ∫ t : ℝ, ‖splineTransform δ k ((2 : ℝ) + t * Complex.I)‖ := by
    intro n
    simp_rw [norm_dirichletTerm]
    rw [MeasureTheory.integral_const_mul]
  have hsum : Summable fun n : ℕ => ∫ t : ℝ, ‖dirichletTerm x δ k n t‖ := by
    simp_rw [hnormint]
    have hL := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm
    refine (hL.mul_left (x ^ 2 * ∫ t : ℝ, ‖splineTransform δ k ((2 : ℝ) + t * Complex.I)‖)).congr
      fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [LSeries.norm_term_eq, hn, ↓reduceIte]
    rw [exp_neg_two_mul_log_sub hx hn, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h2 : ((n : ℝ) ^ (2 : ℂ).re) = (n : ℝ) ^ 2 := by
      rw [show (2 : ℂ).re = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h2]
    generalize (∫ t : ℝ, ‖splineTransform δ k ((2 : ℝ) + t * Complex.I)‖) = M
    rw [div_pow]
    field_simp
  -- the pointwise sum
  have hD : ∀ t : ℝ,
      ∑' n : ℕ, dirichletTerm x δ k n t = smoothIntegrand x δ k (2 + t * Complex.I) := by
    intro t
    simp_rw [dirichletTerm_eq hx]
    rw [tsum_mul_left]
    have hre : (1 : ℝ) < (((2 : ℝ) : ℂ) + t * Complex.I).re := by simp
    have hL : ∑' n : ℕ, LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ))
        ((2 : ℝ) + t * Complex.I) n =
        -deriv riemannZeta ((2 : ℝ) + t * Complex.I) / riemannZeta ((2 : ℝ) + t * Complex.I) :=
      ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    rw [hL]
    unfold smoothIntegrand smoothKernel
    push_cast
    ring
  -- assemble
  have hB : (smoothedPsi x δ k : ℂ) =
      (1 / (2 * Real.pi : ℂ)) * ∑' n : ℕ, ∫ t : ℝ, dirichletTerm x δ k n t := by
    unfold smoothedPsi
    rw [Complex.ofReal_tsum]
    simp_rw [hA]
    rw [tsum_mul_left]
  rw [hB, MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum]
  congr 1
  exact MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ hD)

/-! ### Zeros in a unit window -/

section ZeroCount

open Real MeasureTheory Metric Filter Topology MeromorphicOn
open MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry1Powersum

/-- Jensen's bound on the disc of radius `3` around `c` with `Re c = 2`, for zeros in the closed
disc of radius `21 / 10`: if `‖ζ₁‖ ≤ M` on the circle and `‖c - 1‖ ≤ M`, these zeros, counted
with multiplicity, number at most `10 / 3 (log 4 + log M - log ‖c - 1‖)`. -/
private lemma window_disk_bound {c : ℂ} (hc : c.re = 2) {M : ℝ} (hM : 1 ≤ M)
    (hcM : ‖c - 1‖ ≤ M) (hm : ∀ z ∈ sphere c 3, ‖riemannZeta₁ z‖ ≤ M) (s : Finset ℂ)
    (hs : ∀ z ∈ s, z ∈ closedBall c (21 / 10) ∧ z ≠ 1) :
    ∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) ≤
      10 / 3 * (log 4 + log M - log ‖c - 1‖) := by
  classical
  have hfa : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c (21 / 10)) :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  have hc1 : 1 ≤ ‖c - 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    norm_num [hc]
  have hc' := norm_sub_one_div_four_le_norm_riemannZeta₁ hc
  have hc0 : 0 < ‖riemannZeta₁ c‖ := by linarith
  have hd := AnalyticOnNhd.sum_divisor_le (f := riemannZeta₁) (c := c) (r := 21/10) (R := 3)
    (by norm_num) (by norm_num) hM
    (fun z _ => differentiable_riemannZeta₁.analyticAt z) (norm_pos_iff.mp hc0) (by simpa using hm)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 21 / 10)] at hd
  let g := divisor riemannZeta₁ (closedBall c (21 / 10))
  have hg (z : ℂ) (hz : z ∈ s) : (analyticOrderNatAt riemannZeta z : ℝ) = ((g z : ℤ) : ℝ) := by
    unfold g analyticOrderNatAt
    rw [hfa.divisor_apply (hs z hz).1, analyticOrderAt_riemannZeta₁_eq (hs z hz).2]
    generalize analyticOrderAt riemannZeta z = o
    cases o using ENat.recTopCoe <;> simp
  have hin : ∑ z ∈ s, g z ≤ ∑ᶠ z, g z := by
    have hf := g.finiteSupport (isCompact_closedBall c (21 / 10))
    let b := s ∪ hf.toFinset
    have hb : Function.support (fun z => g z) ⊆ (b : Set ℂ) := fun x hx =>
      Finset.mem_union.mpr (Or.inr (hf.mem_toFinset.mpr hx))
    rw [finsum_eq_sum_of_support_subset _ hb]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun z _ _ =>
      hfa.divisor_nonneg z)
  rw [Finset.sum_congr rfl hg, ← Int.cast_sum]
  refine (Int.cast_le.mpr hin).trans (hd.trans ?_)
  have hr : 3 / 10 ≤ log (3 / (21 / 10)) := by
    have h := log_le_sub_one_of_pos (by norm_num : 0 < (3 / (21 / 10) : ℝ)⁻¹)
    rw [log_inv] at h
    norm_num at h ⊢
    linarith
  rw [div_le_iff₀ (by linarith)]
  have hl : log (M / ‖riemannZeta₁ c‖) ≤ log 4 + log M - log ‖c - 1‖ := by
    rw [← log_mul (by norm_num) (by linarith), ← log_div (by positivity) (by linarith)]
    apply log_le_log (div_pos (by linarith) hc0)
    rw [div_le_div_iff₀ hc0 (by linarith)]
    nlinarith
  have hW : 0 ≤ log 4 + log M - log ‖c - 1‖ := by
    have h1 := log_le_log (by linarith) hcM
    have h2 := log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hr hW]

/-- **Zeros in a window of height one.** For every real `t` and every finite set `s` of zeros
`z` of the Riemann zeta function with `0 < Re z` and `|Im z - t| ≤ 1 / 2`, the sum of their
multiplicities is at most `10 log (|t| + 2) + 28`. -/
private theorem sum_analyticOrderNatAt_halfWindow_le (t : ℝ) (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ |z.im - t| ≤ 1 / 2) :
    ∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) ≤ 10 * log (|t| + 2) + 28 := by
  set c : ℂ := 2 + t * Complex.I with hc
  have hcre : c.re = 2 := by simp [hc]
  have hcim : c.im = t := by simp [hc]
  set B : ℝ := |t| + 7 with hB
  have ht0 := abs_nonneg t
  have hB3 : 3 ≤ B := by linarith
  have hcn : ‖c‖ ≤ 2 + |t| := by
    have := Complex.norm_le_abs_re_add_abs_im c
    rw [hcre, hcim] at this
    norm_num at this
    linarith
  have hm : ∀ z ∈ sphere c 3, ‖riemannZeta₁ z‖ ≤ B ^ 4 := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    apply norm_riemannZeta₁_le_pow_four hB3
    · have h := Complex.abs_re_le_norm (z - c)
      rw [hz, Complex.sub_re, hcre] at h
      linarith [(abs_le.mp h).1]
    · have := norm_sub_norm_le z c
      linarith
  have hsub : ∀ z ∈ s, z ∈ closedBall c (21 / 10) ∧ z ≠ 1 := by
    intro z hz
    obtain ⟨hz0, hre, him⟩ := hs z hz
    have hle : z.re ≤ 1 := le_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz0
    refine ⟨?_, fun h => riemannZeta_one_ne_zero (h ▸ hz0)⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hcre, hcim]
    have h1 := abs_le.mp him
    nlinarith
  have hc1sq : ‖c - 1‖ ^ 2 = 1 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hcre, hcim, Complex.one_re, Complex.one_im]
    ring
  have hc1le : ‖c - 1‖ ≤ B ^ 4 := by
    have h1 : ‖c - 1‖ ≤ B := by
      apply le_of_sq_le_sq _ (by linarith)
      rw [hc1sq]
      nlinarith [sq_abs t]
    have h2 : B ≤ B ^ 4 := by
      have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ B) (by decide : 1 ≤ 4)
      simpa using this
    linarith
  have hd := window_disk_bound hcre (one_le_pow₀ (by linarith : 1 ≤ B)) hc1le hm s hsub
  have hlogB : log B ≤ 2 * log 2 + log (|t| + 2) := by
    have h4 : B ≤ 2 ^ 2 * (|t| + 2) := by rw [hB]; nlinarith
    calc log B ≤ log (2 ^ 2 * (|t| + 2)) := log_le_log (by linarith) h4
      _ = 2 * log 2 + log (|t| + 2) := by
        rw [log_mul (by norm_num) (by positivity), log_pow]
        push_cast
        ring
  have hlogc : log (|t| + 2) - 2 * log 2 ≤ log ‖c - 1‖ := by
    have h4 : (|t| + 2) / 2 ^ 2 ≤ ‖c - 1‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [hc1sq]
      nlinarith [sq_abs t]
    have := log_le_log (by positivity) h4
    rw [log_div (by positivity) (by norm_num), log_pow] at this
    push_cast at this
    linarith
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    ring
  rw [log_pow] at hd
  push_cast at hd
  have h2 := log_two_lt_d9
  nlinarith

/-- **Zero count per window.** For every real `t` and every finite set `S` of zeros `z` of the
Riemann zeta function with `0 < Re z` and `|Im z - t| ≤ 1 / 2`, the sum of their multiplicities is
at most `15 log (|t| + 2) + 50`. -/
public theorem zeta_zero_count_window (t : ℝ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ |z.im - t| ≤ 1 / 2) :
    ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) ≤ 15 * Real.log (|t| + 2) + 50 := by
  have h := sum_analyticOrderNatAt_halfWindow_le t S hS
  have hl : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  linarith

end ZeroCount

/-- For `0 < Re s ≤ 1`, `‖Φ(s)‖ ≤ (x + 1) D ^ (k + 1) / (1 + ‖s‖ ^ 2)` with
`D = δ e ^ δ + e ^ δ + 1`, when `k ≥ 1`. -/
private theorem norm_smoothKernel_le_inv_sq {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re ≤ 1) :
    ‖smoothKernel x δ k s‖ ≤
      (x + 1) * (δ * Real.exp δ + Real.exp δ + 1) ^ (k + 1) / (1 + ‖s‖ ^ 2) := by
  have h := norm_smoothKernel_le_of_mem_strip hx hδ k h0 h1
  have hr : 0 < ‖s‖ := lt_of_lt_of_le h0 (Complex.re_le_norm s)
  set a : ℝ := δ * Real.exp δ with ha
  set b : ℝ := Real.exp δ + 1 with hb
  set r : ℝ := ‖s‖ with hrdef
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  set m : ℝ := min a (b / r) with hm
  have hm0 : 0 ≤ m := le_min ha0 (by positivity)
  have hmD : m ≤ a + b := (min_le_left _ _).trans (by linarith)
  have hsq : m ^ 2 ≤ (a + b) ^ 2 / (1 + r ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1' : m ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hm0 (min_le_left _ _) 2
    have h2' : r * m ≤ b := by
      have := mul_le_mul_of_nonneg_left (min_le_right a (b / r)) hr.le
      rwa [mul_div_cancel₀ _ hr.ne'] at this
    have h3' : (r * m) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) h2' 2
    nlinarith
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hxs : x ^ s.re ≤ x + 1 := by
    rcases le_or_gt 1 x with hx1 | hx1
    · calc x ^ s.re ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 h1
        _ = x := Real.rpow_one x
        _ ≤ x + 1 := by linarith
    · have := Real.rpow_le_one hx.le hx1.le h0.le
      linarith
  have hmk : m ^ (j + 1 + 1) ≤ (a + b) ^ (j + 1 + 1) / (1 + r ^ 2) := by
    calc m ^ (j + 1 + 1) = m ^ j * m ^ 2 := by ring
      _ ≤ (a + b) ^ j * ((a + b) ^ 2 / (1 + r ^ 2)) := by
        gcongr
      _ = (a + b) ^ (j + 1 + 1) / (1 + r ^ 2) := by ring
  calc ‖smoothKernel x δ (j + 1) s‖ ≤ x ^ s.re * m ^ (j + 1 + 1) := h
    _ ≤ (x + 1) * ((a + b) ^ (j + 1 + 1) / (1 + r ^ 2)) := by
        gcongr
    _ = (x + 1) * (δ * Real.exp δ + Real.exp δ + 1) ^ (j + 1 + 1) / (1 + ‖s‖ ^ 2) := by
        rw [ha, hb, hrdef]
        ring

/-- The majorant used for the sum over zeros is summable. -/
private theorem summable_log_div_one_add_sq (K0 : ℝ) (hK0 : 0 ≤ K0) :
    Summable fun m : ℕ => (2 * (30 * Real.log ((m : ℝ) + 1 / 2 + 2) + 113)) *
      (K0 / (1 + (m : ℝ) ^ 2)) := by
  have hmaj : Summable fun m : ℕ => 932 * K0 * ((m : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    have h := (Real.summable_nat_rpow (p := -(3 / 2 : ℝ))).mpr (by norm_num)
    have h' := (summable_nat_add_iff 1).mpr h
    refine (h'.mul_left (932 * K0)).congr fun m => ?_
    push_cast
    ring_nf
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hmaj
  · have hl : 0 ≤ Real.log ((m : ℝ) + 1 / 2 + 2) :=
      Real.log_nonneg (by linarith [m.cast_nonneg (α := ℝ)])
    positivity
  · set y : ℝ := (m : ℝ) + 1 with hy
    have hy1 : 1 ≤ y := by have := m.cast_nonneg (α := ℝ); linarith
    have hy0 : 0 < y := by linarith
    have hsq1 : 1 ≤ y ^ (1 / 2 : ℝ) := Real.one_le_rpow hy1 (by norm_num)
    have hlog : Real.log ((m : ℝ) + 1 / 2 + 2) ≤ 4 * y ^ (1 / 2 : ℝ) := by
      have h1 := Real.log_le_rpow_div (x := (m : ℝ) + 1 / 2 + 2) (by positivity)
        (by norm_num : (0 : ℝ) < 1 / 2)
      have h2 : ((m : ℝ) + 1 / 2 + 2) ^ (1 / 2 : ℝ) ≤ (4 * y) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by rw [hy]; linarith) (by norm_num)
      have h3 : (4 * y) ^ (1 / 2 : ℝ) = 2 * y ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hy0.le, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h3] at h2
      linarith
    have hden : y ^ 2 / 2 ≤ 1 + (m : ℝ) ^ 2 := by
      rw [hy]
      nlinarith [sq_nonneg ((m : ℝ) - 1)]
    have hpow : y ^ (-(3 / 2 : ℝ)) = y ^ (1 / 2 : ℝ) / y ^ 2 := by
      rw [show (-(3 / 2 : ℝ)) = 1 / 2 - 2 by norm_num, Real.rpow_sub hy0, Real.rpow_two]
    rw [hpow]
    have hnum : 2 * (30 * Real.log ((m : ℝ) + 1 / 2 + 2) + 113) ≤ 466 * y ^ (1 / 2 : ℝ) := by
      nlinarith
    have hfrac : K0 / (1 + (m : ℝ) ^ 2) ≤ 2 * K0 / y ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc 2 * (30 * Real.log ((m : ℝ) + 1 / 2 + 2) + 113) * (K0 / (1 + (m : ℝ) ^ 2))
        ≤ 466 * y ^ (1 / 2 : ℝ) * (2 * K0 / y ^ 2) := by
          apply mul_le_mul hnum hfrac (by positivity) (by positivity)
      _ = 932 * K0 * (y ^ (1 / 2 : ℝ) / y ^ 2) := by ring

/-- **Convergence of the zero sum.** For `x > 0`, `δ > 0` and `k ≥ 1`, the terms
`m(ρ) ‖Φ(ρ)‖` over the zeros with positive real part are summable. -/
theorem summable_zeroTerms {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun ρ : positiveReZetaZeros =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖smoothKernel x δ k ρ‖ := by
  set K0 : ℝ := (x + 1) * (δ * Real.exp δ + Real.exp δ + 1) ^ (k + 1) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  have hgs := summable_log_div_one_add_sq K0 hK00
  set g : ℕ → ℝ := fun m => (2 * (30 * Real.log ((m : ℝ) + 1 / 2 + 2) + 113)) *
    (K0 / (1 + (m : ℝ) ^ 2)) with hg
  have hg0 : ∀ m, 0 ≤ g m := by
    intro m
    have hl : 0 ≤ Real.log ((m : ℝ) + 1 / 2 + 2) :=
      Real.log_nonneg (by linarith [m.cast_nonneg (α := ℝ)])
    simp only [hg]
    positivity
  have hre1 : ∀ ρ : positiveReZetaZeros, (ρ : ℂ).re ≤ 1 := fun ρ =>
    le_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h ρ.2.1
  let N : positiveReZetaZeros → ℕ := fun ρ => ⌊|(ρ : ℂ).im|⌋₊
  refine summable_of_sum_le (c := ∑' m, g m) (fun ρ => by positivity) (fun u => ?_)
  calc ∑ ρ ∈ u, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖smoothKernel x δ k ρ‖
      ≤ ∑ ρ ∈ u, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (K0 / (1 + ((N ρ : ℕ) : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (norm_smoothKernel_le_inv_sq hx hδ hk ρ.2.2 (hre1 ρ)).trans ?_
        have hN : ((N ρ : ℕ) : ℝ) ≤ ‖(ρ : ℂ)‖ :=
          (Nat.floor_le (abs_nonneg _)).trans (Complex.abs_im_le_norm _)
        have hN0 : (0 : ℝ) ≤ (N ρ : ℕ) := Nat.cast_nonneg _
        apply div_le_div_of_nonneg_left hK00 (by positivity)
        nlinarith
    _ = ∑ m ∈ u.image N, ∑ ρ ∈ u with N ρ = m,
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (K0 / (1 + ((m : ℕ) : ℝ) ^ 2)) := by
        rw [Finset.sum_image']
        intro m _
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        rw [(Finset.mem_filter.mp hρ).2]
    _ ≤ ∑ m ∈ u.image N, g m := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        set F := u.filter (fun ρ => N ρ = m) with hF
        rw [← Finset.sum_filter_add_sum_filter_not F (fun ρ => 0 ≤ (ρ : ℂ).im)]
        have hpos := sum_analyticOrderNatAt_halfWindow_le ((m : ℝ) + 1 / 2)
          ((F.filter (fun ρ : positiveReZetaZeros => 0 ≤ (ρ : ℂ).im)).map
            (Function.Embedding.subtype _)) (by
            intro z hz
            obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp hz
            obtain ⟨hρF, him⟩ := Finset.mem_filter.mp hρ
            have hNm : N ρ = m := (Finset.mem_filter.mp hρF).2
            have hfl := (Nat.floor_eq_iff (abs_nonneg _)).mp hNm
            rw [abs_of_nonneg him] at hfl
            refine ⟨ρ.2.1, ρ.2.2, ?_⟩
            simp only [Function.Embedding.coe_subtype]
            rw [abs_le]
            constructor <;> linarith [hfl.1, hfl.2])
        have hneg := sum_analyticOrderNatAt_halfWindow_le (-((m : ℝ) + 1 / 2))
          ((F.filter (fun ρ : positiveReZetaZeros => ¬ 0 ≤ (ρ : ℂ).im)).map
            (Function.Embedding.subtype _)) (by
            intro z hz
            obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp hz
            obtain ⟨hρF, him⟩ := Finset.mem_filter.mp hρ
            have hNm : N ρ = m := (Finset.mem_filter.mp hρF).2
            have hfl := (Nat.floor_eq_iff (abs_nonneg _)).mp hNm
            rw [abs_of_neg (not_le.mp him)] at hfl
            refine ⟨ρ.2.1, ρ.2.2, ?_⟩
            simp only [Function.Embedding.coe_subtype]
            rw [abs_le]
            constructor <;> linarith [hfl.1, hfl.2])
        rw [Finset.sum_map] at hpos hneg
        simp only [Function.Embedding.coe_subtype] at hpos hneg
        have hm0 : 0 ≤ (m : ℝ) + 1 / 2 := by positivity
        rw [abs_of_nonneg hm0] at hpos
        rw [abs_neg, abs_of_nonneg hm0] at hneg
        have hl0 : 0 ≤ Real.log ((m : ℝ) + 1 / 2 + 2) := Real.log_nonneg (by linarith)
        linarith
    _ ≤ ∑' m, g m := Summable.sum_le_tsum _ (fun m _ => hg0 m) hgs

/-- On the line `Re s = 2`, `‖ζ'/ζ(2 - i t)‖ ≤ ‖ζ'/ζ(2)‖`. -/
theorem norm_logDeriv_riemannZeta_two_sub_le (t : ℝ) :
    ‖logDeriv riemannZeta (2 - t * Complex.I)‖ ≤ ‖logDeriv riemannZeta 2‖ := by
  have hL : ∀ s : ℂ, 1 < s.re → logDeriv riemannZeta s =
      -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
    intro s hs
    rw [logDeriv_apply, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    ring
  have h1 : (1 : ℝ) < (2 - t * Complex.I).re := by simp
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  rw [hL _ h1, hL _ h2, norm_neg, norm_neg]
  have hs := (ArithmeticFunction.LSeriesSummable_vonMangoldt h1).norm
  have hterm : ∀ n : ℕ,
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 - t * Complex.I) n‖ =
        ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖ := by
    intro n
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp
  have hreal : ∀ n : ℕ, LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n =
      ((‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖ : ℝ) : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.norm_term_eq]
    simp only [hn, ↓reduceIte]
    rw [LSeries.term_of_ne_zero hn, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h2' : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ (2 : ℂ).re : ℝ) : ℂ) := by
      rw [show (2 : ℂ).re = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      push_cast
      ring
    rw [h2']
    push_cast
    ring
  calc ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 - t * Complex.I)‖
      ≤ ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
          (2 - t * Complex.I) n‖ := norm_tsum_le_tsum_norm hs
    _ = ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖ :=
        tsum_congr hterm
    _ = ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2‖ := by
        unfold LSeries
        rw [tsum_congr hreal, ← Complex.ofReal_tsum, Complex.norm_real,
          Real.norm_of_nonneg (tsum_nonneg fun n => norm_nonneg _)]

end MetaMathlibExt
