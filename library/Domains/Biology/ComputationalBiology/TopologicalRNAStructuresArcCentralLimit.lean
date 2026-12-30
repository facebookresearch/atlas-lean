/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructures
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresSingularExpansion
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Moments.ComplexMGF
import MathlibExt.Analysis.GilPelaez
import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# Central limit theorem for the number of arcs of RNA structures

For `g, λ, r ≥ 1` with `λ ≤ r + 1`, the number of arcs of a uniformly random genus-`g` structure on
`n` nucleotides, centred at `μ n` and divided by `√(n σ²)` with `μ = arcMean λ r` and
`σ² = arcVariance λ r`, converges in distribution to the standard Gaussian law with speed
`O(n^{-1/2})` (`normalizedArcCDF_clt`).

The file also contains, as private statements:

* `exists_smoothing_bound`: Esseen's smoothing inequality, which bounds the distance between two
  distribution functions in terms of their characteristic functions on an interval;
* `exists_quasi_power_bound`: a normal limit with speed `O(n^{-1/2})` for laws whose moment
  generating functions are bounded multiples of `exp (n u(s))` uniformly for complex `s` near `0`,
  where `u` is analytic, `u(0) = 0`, `u'(0)` is real and `u''(0) > 0`;
* `arcVariance_pos`: the variance constant `σ²` is positive;
* `UniformAsymptotics.analyticAt` and `UniformAsymptotics.exists_transform_bound`: for the
  holomorphic coefficient polynomials `a n` of the number of arcs, which are
  `c(y) p(n) ρ(y)⁻ⁿ (1 + O(1 / n))` uniformly near `y = 1` with `p(n) ≠ 0` for `n ≥ 1`, `c`
  continuous at `1` and both `c` and `ρ` nonzero near `1`, the root `ρ` is analytic at `1` and,
  for large `n` and complex `s` near `0`, the quotients `a n (eˢ) / a n 1` are bounded multiples
  of `(ρ(1) / ρ(eˢ))ⁿ`.

## References

* [T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*
  (Section 4, Theorem 9, equations (12) and (13))][LiReidys2016Statistics] (not read; unverified).
* [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IX.4.2, Theorem IX.5, for the smoothing
  inequality; §IX.5, Theorem IX.8, for quasi-powers)][flajolet2009analytic] (not read; unverified).

The theorem is due to T. J. X. Li and C. M. Reidys (Theorem 9, equations (12) and (13)); it is
formalized here.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ArcCentralLimit

/-! ### Smoothing with a kernel of compactly supported Fourier transform -/

/-- The kernel `2 (1 - cos v) / v²`, as a cosine integral over `[0, 1]`. -/
private noncomputable def kernel (v : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, 2 * (1 - t) * Real.cos (t * v)

private theorem kernel_zero : kernel 0 = 1 := by
  have h : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => 2 * t - t ^ 2) (2 * (1 - t)) t := by
    intro t _
    have := ((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_pow 2 t)
    refine this.congr_deriv ?_
    norm_num
    ring
  simp only [kernel, mul_zero, Real.cos_zero, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

private theorem kernel_eq {v : ℝ} (hv : v ≠ 0) : kernel v = 2 * (1 - Real.cos v) / v ^ 2 := by
  have h : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => 2 * (1 - t) * (Real.sin (t * v) / v) - 2 * (Real.cos (t * v) / v ^ 2))
      (2 * (1 - t) * Real.cos (t * v)) t := by
    intro t _
    have h0 : HasDerivAt (fun t : ℝ => t * v) v t := by simpa using (hasDerivAt_id t).mul_const v
    have h1 : HasDerivAt (fun t : ℝ => Real.sin (t * v) / v) (Real.cos (t * v) * v / v) t :=
      h0.sin.div_const v
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (t * v) / v ^ 2)
        (-Real.sin (t * v) * v / v ^ 2) t := h0.cos.div_const _
    have h3 : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (2 * (-1)) t :=
      ((hasDerivAt_id t).const_sub 1).const_mul 2
    refine ((h3.mul h1).sub (h2.const_mul 2)).congr_deriv ?_
    field_simp
    ring
  rw [kernel, intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self, mul_zero, one_mul, zero_mul, zero_sub, sub_zero, mul_one, Real.sin_zero,
    zero_div, Real.cos_zero, one_div, sub_neg_eq_add]
  field_simp
  ring

private theorem kernel_nonneg (v : ℝ) : 0 ≤ kernel v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [kernel_zero]; exact zero_le_one
  · rw [kernel_eq hv]
    have := Real.cos_le_one v
    positivity

private theorem kernel_neg (v : ℝ) : kernel (-v) = kernel v := by
  simp [kernel]

private theorem continuous_kernel : Continuous kernel :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun v t => 2 * (1 - t) * Real.cos (t * v)) (by fun_prop) 0 1

private theorem kernel_le (v : ℝ) : kernel v ≤ 5 * (1 + v ^ 2)⁻¹ := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [kernel_zero]; norm_num
  have hv2 : 0 < v ^ 2 := by positivity
  rw [kernel_eq hv, ← div_eq_mul_inv, div_le_div_iff₀ hv2 (by positivity)]
  have h1 := Real.neg_one_le_cos v
  have h2 := Real.one_sub_sq_div_two_le_cos (x := v)
  nlinarith

private theorem integrable_kernel : Integrable kernel :=
  (integrable_inv_one_add_sq.const_mul 5).mono' continuous_kernel.aestronglyMeasurable
    (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (kernel_nonneg v)]; exact kernel_le v)

/-- The total mass of the kernel. -/
private noncomputable def mass : ℝ := ∫ v, kernel v

private theorem mass_pos : 0 < mass :=
  integral_pos_of_integrable_nonneg_ne_zero continuous_kernel integrable_kernel kernel_nonneg
    (x := 0) (by rw [kernel_zero]; exact one_ne_zero)

/-- The mass of the kernel on `(-∞, u)`. -/
private theorem setIntegral_kernel (u : ℝ) : ∫ v in Iio u, kernel v =
    mass / 2 + ∫ t in (0 : ℝ)..1, 2 * (1 - t) * (u * Real.sinc (t * u)) := by
  have h0 : ∫ v in Iic (0 : ℝ), kernel v = mass / 2 := by
    have h1 : ∫ v in Iic (0 : ℝ), kernel v = ∫ v in Ioi (0 : ℝ), kernel v := by
      have := integral_comp_neg_Iic (0 : ℝ) kernel
      simpa [kernel_neg] using this
    have h2 : (∫ v in Iic (0 : ℝ), kernel v) + ∫ v in Ioi (0 : ℝ), kernel v = mass := by
      rw [← compl_Iic]
      exact integral_add_compl measurableSet_Iic integrable_kernel
    linarith
  have h1 : ∫ v in (0 : ℝ)..u, kernel v =
      ∫ t in (0 : ℝ)..1, 2 * (1 - t) * (u * Real.sinc (t * u)) := by
    simp only [kernel]
    rw [intervalIntegral_intervalIntegral_swap]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      have : ∀ v ∈ uIcc (0 : ℝ) u, HasDerivAt (fun v : ℝ => Real.sin (t * v) / t)
          (Real.cos (t * v)) v := by
        intro v _
        have h0 : HasDerivAt (fun v : ℝ => t * v) t v := by
          simpa using (hasDerivAt_id v).const_mul t
        refine (h0.sin.div_const t).congr_deriv ?_
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this
        (Continuous.intervalIntegrable (by fun_prop) _ _), Real.sinc_of_ne_zero (mul_ne_zero ht hu)]
      simp only [mul_zero, Real.sin_zero, zero_div, sub_zero]
      field_simp
    · have hc : Continuous (Function.uncurry fun v t : ℝ => 2 * (1 - t) * Real.cos (t * v)) := by
        fun_prop
      exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [← h1, ← h0, ← integral_Iic_eq_integral_Iio]
  have := intervalIntegral.integral_Iic_sub_Iic (f := kernel) (μ := volume) (a := 0) (b := u)
    integrable_kernel.integrableOn integrable_kernel.integrableOn
  linarith

/-- The distribution function of `P`, smoothed with the kernel at scale `1 / T`, is a mean over
`P`. -/
private theorem integral_measureReal_mul_kernel (P : Measure ℝ) [IsProbabilityMeasure P] {T : ℝ}
    (hT : 0 < T) (x : ℝ) : ∫ v, P.real (Iio (x - v / T)) * kernel v =
      ∫ z, (∫ v in Iio (T * (x - z)), kernel v) ∂P := by
  set A : Set (ℝ × ℝ) := {p | p.2 < x - p.1 / T} with hA
  have hAm : MeasurableSet A := measurableSet_lt (by fun_prop) (by fun_prop)
  have hint : Integrable (Function.uncurry fun v z => A.indicator (fun p => kernel p.1) (v, z))
      (volume.prod P) := (integrable_kernel.comp_fst P).indicator hAm
  have h1 : ∀ v : ℝ, ∫ z, A.indicator (fun p => kernel p.1) (v, z) ∂P =
      P.real (Iio (x - v / T)) * kernel v := by
    intro v
    have : (fun z => A.indicator (fun p => kernel p.1) (v, z)) =
        (Iio (x - v / T)).indicator fun _ => kernel v := by
      funext z
      simp [indicator, hA]
    rw [this, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul]
  have h2 : ∀ z : ℝ, ∫ v, A.indicator (fun p => kernel p.1) (v, z) =
      ∫ v in Iio (T * (x - z)), kernel v := by
    intro z
    have : (fun v => A.indicator (fun p => kernel p.1) (v, z)) =
        (Iio (T * (x - z))).indicator kernel := by
      funext v
      have : z < x - v / T ↔ v < T * (x - z) := by
        rw [lt_sub_comm, div_lt_iff₀ hT, mul_comm]
      simp [indicator, hA, this]
    rw [this, integral_indicator measurableSet_Iio]
  simp_rw [← h1, ← h2]
  exact integral_integral_swap hint

private theorem integrable_sinc_prod (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Integrable id P) (T x : ℝ) : Integrable (Function.uncurry fun t z : ℝ =>
      2 * (1 - t) * (T * (x - z) * Real.sinc (t * (T * (x - z)))))
      ((volume.restrict (uIoc 0 1)).prod P) := by
  have h1 : Integrable (fun t : ℝ => 2 * (1 - t)) (volume.restrict (uIoc 0 1)) :=
    ((by fun_prop : Continuous fun t : ℝ => 2 * (1 - t)).intervalIntegrable 0 1).def'
  have h2 : Integrable (fun z => T * (x - z)) P := ((integrable_const x).sub hP).const_mul T
  refine (h1.mul_prod h2).mono (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun p => ?_)
  simp only [Function.uncurry, norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
    (Real.abs_sinc_le_one _)) (by positivity)

/-- The mean of `integral_measureReal_mul_kernel`, as an integral over the support of the Fourier
transform of the kernel. -/
private theorem integral_setIntegral_kernel (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Integrable id P) (T x : ℝ) :
    ∫ z, (∫ v in Iio (T * (x - z)), kernel v) ∂P = mass / 2 + ∫ t in (0 : ℝ)..1,
      2 * (1 - t) * ∫ z, T * (x - z) * Real.sinc (t * (T * (x - z))) ∂P := by
  have hint := integrable_sinc_prod P hP T x
  simp_rw [setIntegral_kernel]
  rw [integral_add (integrable_const _), integral_const, probReal_univ, one_smul,
    ← intervalIntegral_integral_swap hint]
  · congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact integral_const_mul _ _
  · simp_rw [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    rw [uIoc_of_le (zero_le_one' ℝ)] at hint
    exact hint.integral_prod_right

/-- The inner integral of `integral_setIntegral_kernel`, in terms of the characteristic function of
`P`. -/
private theorem integral_mul_sinc_eq (P : Measure ℝ) [IsProbabilityMeasure P] {t : ℝ}
    (ht : 0 < t) (T x : ℝ) : ∫ z, T * (x - z) * Real.sinc (t * (T * (x - z))) ∂P =
      -(Complex.exp (-(↑(t * T) * x) * Complex.I) * charFun P (t * T)).im / t := by
  rw [MathlibExt.Analysis.GilPelaez.im_cexp_mul_charFun, ← integral_neg, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [show t * T * (z - x) = -(t * (T * (x - z))) by ring, Real.sin_neg, neg_neg]
  rcases eq_or_ne (T * (x - z)) 0 with h | h
  · simp [h]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero ht.ne' h), mul_div_assoc', mul_comm t,
      mul_div_mul_left _ _ h]

/-- **Smoothed comparison.** The difference of two smoothed distribution functions is controlled by
the difference of the characteristic functions on `(0, T]`. -/
private theorem abs_integral_sub_mul_kernel_le {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : Integrable id P) (hQ : Integrable id Q) {T : ℝ} (hT : 0 < T)
    {h : ℝ → ℝ} (h0 : ∀ s, 0 ≤ h s) (hi : Integrable h)
    (hh : ∀ s ∈ Ioc 0 T, ‖charFun P s - charFun Q s‖ ≤ s * h s) (x : ℝ) :
    |(∫ v, P.real (Iio (x - v / T)) * kernel v) - ∫ v, Q.real (Iio (x - v / T)) * kernel v| ≤
      2 * ∫ s, h s := by
  have hint : ∀ R : Measure ℝ, IsProbabilityMeasure R → Integrable id R →
      IntervalIntegrable (fun t : ℝ => 2 * (1 - t) *
        ∫ z, T * (x - z) * Real.sinc (t * (T * (x - z))) ∂R) volume 0 1 := by
    intro R _ hR
    rw [intervalIntegrable_iff]
    refine (integrable_sinc_prod R hR T x).integral_prod_left.congr (ae_of_all _ fun t => ?_)
    exact integral_const_mul (2 * (1 - t)) _
  rw [integral_measureReal_mul_kernel P hT, integral_measureReal_mul_kernel Q hT,
    integral_setIntegral_kernel P hP, integral_setIntegral_kernel Q hQ, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub (hint P inferInstance hP) (hint Q inferInstance hQ),
    ← Real.norm_eq_abs]
  have hi' : IntervalIntegrable (fun t => 2 * T * h (t * T)) volume 0 1 :=
    ((hi.comp_mul_right' hT.ne').const_mul (2 * T)).intervalIntegrable
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => 2 * T * h (t * T))
    zero_le_one (ae_of_all _ fun t ht => ?_) hi').trans ?_
  · have h2 : 0 ≤ 1 - t := by linarith [ht.2]
    have h3 : t * T ∈ Ioc 0 T := ⟨mul_pos ht.1 hT, by nlinarith [ht.2]⟩
    have h4 : ‖Complex.exp (-(↑(t * T) * x) * Complex.I)‖ = 1 := by
      rw [show -(((t * T : ℝ) : ℂ) * x) * Complex.I = ((-(t * T * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [integral_mul_sinc_eq P ht.1, integral_mul_sinc_eq Q ht.1, ← mul_sub, ← sub_div,
      ← neg_sub', ← Complex.sub_im, ← mul_sub, norm_mul, norm_div, norm_neg,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (1 - t)), Real.norm_of_nonneg ht.1.le]
    have h5 : ‖(Complex.exp (-(↑(t * T) * x) * Complex.I) *
        (charFun P (t * T) - charFun Q (t * T))).im‖ ≤ t * T * h (t * T) := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, h4, one_mul]
      exact hh _ h3
    calc 2 * (1 - t) * (_ / t) ≤ 2 * 1 * (t * T * h (t * T) / t) := by
          have := ht.1
          gcongr
          linarith
      _ = 2 * T * h (t * T) := by
          have := ht.1.ne'
          field_simp
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_right _ hT.ne',
      zero_mul, one_mul, smul_eq_mul, mul_assoc, mul_inv_cancel_left₀ hT.ne',
      intervalIntegral.integral_of_le hT.le]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi (ae_of_all _ h0)) zero_le_two

private theorem integrable_comp_mul_kernel {D : ℝ → ℝ} (hD : Measurable D) {η : ℝ}
    (hη : ∀ x, |D x| ≤ η) (T x : ℝ) : Integrable fun v => D (x - v / T) * kernel v := by
  refine (integrable_kernel.const_mul η).mono' ?_ (ae_of_all _ fun v => ?_)
  · exact ((hD.comp (by fun_prop)).mul continuous_kernel.measurable).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (kernel_nonneg v)]
    exact mul_le_mul_of_nonneg_right (hη _) (kernel_nonneg v)

/-- **Undoing the smoothing.** Let `|D| ≤ η`, let the smoothed values of `D` be at most `B`, and
let `[-a, a]` carry three quarters of the mass of the kernel. If `D x₀ - ε ≤ D (x₁ - v / T)` for
every `v ∈ [-a, a]`, then `D x₀ ≤ ε + η / 3 + 4 B / (3 mass)`. -/
private theorem le_of_smoothed_le {D : ℝ → ℝ} (hD : Measurable D) {T a ε η B : ℝ}
    (hη : ∀ x, |D x| ≤ η) (ha : 3 / 4 * mass ≤ ∫ v in Icc (-a) a, kernel v)
    (hB0 : 0 ≤ B) (hB : ∀ x, ∫ v, D (x - v / T) * kernel v ≤ B) {x₀ x₁ : ℝ}
    (h1 : ∀ v ∈ Icc (-a) a, D x₀ - ε ≤ D (x₁ - v / T)) :
    D x₀ ≤ ε + η / 3 + 4 / (3 * mass) * B := by
  have hm := mass_pos
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη 0)
  rcases le_or_gt (D x₀ - ε + η) 0 with h0 | h0
  · have : 0 ≤ 4 / (3 * mass) * B := by positivity
    linarith
  have hi1 := integrable_comp_mul_kernel hD hη T x₁
  have hi2 : Integrable fun v =>
      (D x₀ - ε + η) * (Icc (-a) a).indicator kernel v - η * kernel v :=
    ((integrable_kernel.indicator measurableSet_Icc).const_mul _).sub
      (integrable_kernel.const_mul η)
  have h2 : ∫ v, ((D x₀ - ε + η) * (Icc (-a) a).indicator kernel v - η * kernel v) ≤
      ∫ v, D (x₁ - v / T) * kernel v := by
    refine integral_mono hi2 hi1 fun v => ?_
    have hk := kernel_nonneg v
    by_cases hv : v ∈ Icc (-a) a
    · have := h1 v hv
      simp only [indicator_of_mem hv]
      nlinarith
    · have := (abs_le.mp (hη (x₁ - v / T))).1
      simp only [indicator_of_notMem hv]
      nlinarith
  rw [integral_sub ((integrable_kernel.indicator measurableSet_Icc).const_mul _)
    (integrable_kernel.const_mul η), integral_const_mul, integral_const_mul,
    integral_indicator measurableSet_Icc] at h2
  have h3 := h2.trans (hB x₁)
  change _ - η * mass ≤ B at h3
  have h4 : (D x₀ - ε + η) * (3 / 4 * mass) - η * mass ≤ B :=
    (sub_le_sub_right (mul_le_mul_of_nonneg_left ha h0.le) _).trans h3
  have h5 : D x₀ - ε - η / 3 ≤ 4 / (3 * mass) * B := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Some interval `[-a, a]` carries three quarters of the mass of the kernel. -/
private theorem exists_window : ∃ a : ℝ, 0 ≤ a ∧ 3 / 4 * mass ≤ ∫ v in Icc (-a) a, kernel v := by
  have h := intervalIntegral_tendsto_integral integrable_kernel
    (tendsto_neg_atTop_atBot.comp tendsto_id) tendsto_id
  have h1 : 3 / 4 * mass < ∫ v, kernel v := by
    change 3 / 4 * mass < mass
    linarith [mass_pos]
  obtain ⟨a, ha, ha0⟩ := ((h.eventually (lt_mem_nhds h1)).and (eventually_ge_atTop 0)).exists
  refine ⟨a, ha0, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  exact ha.le

/-- **Esseen's smoothing inequality**, with an unspecified absolute constant `C`: if `P` and `Q`
are laws with a mean, the distribution function of `Q` has slopes at most `m`, and their
characteristic functions differ by at most `s h(s)` at every `s ∈ (0, T]`, then their distribution
functions differ by at most `C (∫ h + m / T)` everywhere. -/
private theorem exists_smoothing_bound : ∃ C : ℝ, 0 < C ∧ ∀ (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q], Integrable id P → Integrable id Q →
    ∀ (m T : ℝ) (h : ℝ → ℝ), 0 ≤ m → 0 < T →
    (∀ x y, x ≤ y → Q.real (Iio y) ≤ Q.real (Iio x) + m * (y - x)) →
    (∀ s, 0 ≤ h s) → Integrable h → (∀ s ∈ Ioc 0 T, ‖charFun P s - charFun Q s‖ ≤ s * h s) →
    ∀ x, |P.real (Iio x) - Q.real (Iio x)| ≤ C * ((∫ s, h s) + m / T) := by
  obtain ⟨a, ha0, ha⟩ := exists_window
  have hm := mass_pos
  refine ⟨4 / mass + 3 * a + 1, by positivity, ?_⟩
  intro P Q _ _ hP hQ m T h hm0 hT hQm h0 hi hh
  set I := ∫ s, h s
  have hI0 : 0 ≤ I := integral_nonneg h0
  set D : ℝ → ℝ := fun x => P.real (Iio x) - Q.real (Iio x) with hD
  have hPm : Monotone fun x => P.real (Iio x) := fun x y hxy =>
    measureReal_mono (Iio_subset_Iio hxy)
  have hQm' : Monotone fun x => Q.real (Iio x) := fun x y hxy =>
    measureReal_mono (Iio_subset_Iio hxy)
  have hDm : Measurable D := hPm.measurable.sub hQm'.measurable
  have hD1 : ∀ x, |D x| ≤ 1 := fun x => by
    have h1 : P.real (Iio x) ≤ 1 := measureReal_le_one
    have h2 : Q.real (Iio x) ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ P.real (Iio x) := measureReal_nonneg
    have h4 : 0 ≤ Q.real (Iio x) := measureReal_nonneg
    rw [abs_le]
    constructor <;> simp only [hD] <;> linarith
  have hbdd : BddAbove (range fun x => |D x|) := ⟨1, by rintro _ ⟨x, rfl⟩; exact hD1 x⟩
  set η := ⨆ x, |D x|
  have hDη : ∀ x, |D x| ≤ η := fun x => le_ciSup hbdd x
  have hsm : ∀ x, |∫ v, D (x - v / T) * kernel v| ≤ 2 * I := by
    intro x
    have := abs_integral_sub_mul_kernel_le hP hQ hT h0 hi hh x
    rw [← integral_sub] at this
    · simpa only [hD, sub_mul] using this
    · exact integrable_comp_mul_kernel hPm.measurable (η := 1)
        (fun x => by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one) T x
    · exact integrable_comp_mul_kernel hQm'.measurable (η := 1)
        (fun x => by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one) T x
  have hwin : ∀ v ∈ Icc (-a) a, |v / T| ≤ a / T := fun v hv => by
    rw [abs_div, abs_of_pos hT]
    exact div_le_div_of_nonneg_right (abs_le.mpr hv) hT.le
  -- `D` drops by at most `2 m a / T` on an interval of length at most `2 a / T`
  have hdrop : ∀ y z, y ≤ z → z - y ≤ 2 * (a / T) → D y - m * (2 * (a / T)) ≤ D z := by
    intro y z hyz hz
    have h1 : P.real (Iio y) ≤ P.real (Iio z) := hPm hyz
    have h2 := hQm y z hyz
    have h3 := mul_le_mul_of_nonneg_left hz hm0
    simp only [hD]
    linarith
  have key : ∀ x, |D x| ≤ m * (2 * (a / T)) + η / 3 + 4 / (3 * mass) * (2 * I) := by
    intro x
    refine abs_le'.mpr ⟨?_, ?_⟩
    · refine le_of_smoothed_le hDm hDη ha (by positivity) (fun x => (abs_le.mp (hsm x)).2)
        (x₁ := x + a / T) fun v hv => ?_
      obtain ⟨h1, h2⟩ := abs_le.mp (hwin v hv)
      exact hdrop _ _ (by linarith) (by linarith)
    · refine le_of_smoothed_le (D := fun x => -D x) (T := T) hDm.neg
        (fun x => by rw [abs_neg]; exact hDη x) ha (by positivity) (fun x => ?_) (x₁ := x - a / T)
        fun v hv => ?_
      · simp only [neg_mul, integral_neg]
        exact neg_le.mp (abs_le.mp (hsm x)).1
      · obtain ⟨h1, h2⟩ := abs_le.mp (hwin v hv)
        have h3 := hdrop (x - a / T - v / T) x (by linarith) (by linarith)
        linarith
  have hle : η ≤ m * (2 * (a / T)) + η / 3 + 4 / (3 * mass) * (2 * I) := ciSup_le key
  intro x
  have hmT : 0 ≤ m / T := by positivity
  calc |D x| ≤ η := hDη x
    _ ≤ 3 * a * (m / T) + 4 / mass * I := by
        have e1 : 4 / (3 * mass) * (2 * I) = 2 / 3 * (4 / mass * I) := by
          field_simp
        have e2 : m * (2 * (a / T)) = 2 * a * (m / T) := by ring
        rw [e1, e2] at hle
        linarith
    _ ≤ _ := by
        have : 0 ≤ 4 / mass := by positivity
        nlinarith [mul_nonneg this hmT, mul_nonneg ha0 hI0, mul_nonneg ha0 hmT]

/-! ### Quasi-powers -/

/-- An analytic function that vanishes at `0` is its quadratic Taylor polynomial up to a cubic
error. -/
private theorem exists_taylor_bound {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 0) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ DifferentiableOn ℂ u (Metric.ball 0 r) ∧ ∀ s, ‖s‖ < r →
      ‖u s - (deriv u 0 * s + deriv (deriv u) 0 * s ^ 2 / 2)‖ ≤ C * ‖s‖ ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := (hu.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 3).exists_nonneg
  have h1 := hC.bound.and (hu.eventually_analyticAt)
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.mp h1
  refine ⟨r, hr, C, hC0, fun s hs => (h2 s hs).2.differentiableAt.differentiableWithinAt,
    fun s hs => ?_⟩
  have h3 := (h2 s (by simpa using hs)).1
  simp only [zero_add, FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    Finset.sum_range_zero, hu0, iteratedDeriv_succ, iteratedDeriv_zero,
    FormalMultilinearSeries.ofScalars_apply_eq, norm_pow, norm_norm] at h3
  convert h3 using 3
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, smul_eq_mul, mul_one,
    Nat.factorial_one, pow_one, zero_add, Nat.factorial_two, Nat.cast_ofNat, add_right_inj]
  ring

/-- The standard normal distribution function has slopes at most `1`. -/
private theorem measureReal_Iio_gaussianReal_le {x y : ℝ} (h : x ≤ y) :
    (gaussianReal 0 1).real (Iio y) ≤ (gaussianReal 0 1).real (Iio x) + 1 * (y - x) := by
  have e : ∀ z : ℝ, (gaussianReal 0 1).real (Iio z) = cdf (gaussianReal 0 1) z := fun z => by
    rw [measureReal_Iio_gaussianReal 0 z one_ne_zero]
    simp
  rw [e, e]
  have hd : Differentiable ℝ fun z => cdf (gaussianReal 0 1) z := fun z =>
    (hasDerivAt_stdNormal_cdf z).differentiableAt
  have h1 : ∀ z, deriv (fun z => cdf (gaussianReal 0 1) z) z ≤ 1 := fun z => by
    rw [(hasDerivAt_stdNormal_cdf z).deriv, gaussianPDFReal]
    have h2 : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ?_)
      rw [NNReal.coe_one]
      linarith [Real.pi_gt_three]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le h2).trans (Real.exp_le_one_iff.mpr ?_)
    rw [neg_div]
    exact neg_nonpos.mpr (by positivity)
  have := image_sub_le_mul_sub_of_deriv_le hd h1 h
  linarith

private theorem norm_exp_mul_sub_one_le (z R : ℂ) :
    ‖Complex.exp z * R - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ * ‖R‖ + ‖R - 1‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one] at h
  calc ‖Complex.exp z * R - 1‖ = ‖(Complex.exp z - 1) * R + (R - 1)‖ := by congr 1; ring
    _ ≤ ‖Complex.exp z - 1‖ * ‖R‖ + ‖R - 1‖ := (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ _ := by gcongr

/-- The characteristic function of an affine image of `ν`, in terms of the moment generating
function of `ν`. -/
private theorem charFun_map_sub_div (ν : Measure ℝ) (a c τ : ℝ) :
    charFun (ν.map fun x => (x - a) / c) τ =
      Complex.exp (-(a * (((τ / c : ℝ) : ℂ) * Complex.I))) *
        complexMGF id ν (((τ / c : ℝ) : ℂ) * Complex.I) := by
  rw [charFun_apply_real, integral_map (by fun_prop)
    (Continuous.aestronglyMeasurable (by fun_prop)), complexMGF, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [id]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The Gaussian factor `exp (-τ² / 2)` absorbs a relative error `exp w * R - 1` with `‖w‖` at most
`A τ² (τ / c) ≤ τ² / 4`. -/
private theorem exp_mul_norm_exp_mul_sub_one_le {A B C c τ : ℝ} {w R : ℂ}
    (hw : ‖w‖ ≤ A * τ ^ 2 * (τ / c)) (hw' : A * τ ^ 2 * (τ / c) ≤ τ ^ 2 / 4) (hR : ‖R‖ ≤ C)
    (hR1 : ‖R - 1‖ ≤ B * (τ / c)) :
    Real.exp (-(τ ^ 2 / 2)) * ‖Complex.exp w * R - 1‖ ≤
      τ * ((C * A * τ ^ 2 + B) * Real.exp (-(1 / 4) * τ ^ 2) / c) := by
  have h1 : 0 ≤ A * τ ^ 2 * (τ / c) := (norm_nonneg _).trans hw
  have h2 : Real.exp (-(τ ^ 2 / 2)) * Real.exp (τ ^ 2 / 4) = Real.exp (-(1 / 4) * τ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (-(τ ^ 2 / 2)) ≤ Real.exp (-(1 / 4) * τ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg τ])
  calc Real.exp (-(τ ^ 2 / 2)) * ‖Complex.exp w * R - 1‖
      ≤ Real.exp (-(τ ^ 2 / 2)) *
          (A * τ ^ 2 * (τ / c) * Real.exp (τ ^ 2 / 4) * C + B * (τ / c)) := by
        refine mul_le_mul_of_nonneg_left ((norm_exp_mul_sub_one_le _ _).trans ?_)
          (Real.exp_pos _).le
        gcongr
        exact hw.trans hw'
    _ = C * A * τ ^ 2 * (τ / c) * (Real.exp (-(τ ^ 2 / 2)) * Real.exp (τ ^ 2 / 4)) +
          Real.exp (-(τ ^ 2 / 2)) * (B * (τ / c)) := by ring
    _ ≤ C * A * τ ^ 2 * (τ / c) * Real.exp (-(1 / 4) * τ ^ 2) +
          Real.exp (-(1 / 4) * τ ^ 2) * (B * (τ / c)) := by
        rw [h2]
        exact add_le_add_right (mul_le_mul_of_nonneg_right h3 ((norm_nonneg _).trans hR1)) _
    _ = τ * ((C * A * τ ^ 2 + B) * Real.exp (-(1 / 4) * τ ^ 2) / c) := by ring

private theorem integrable_majorant (a b : ℝ) :
    Integrable fun t : ℝ => (a * t ^ 2 + b) * Real.exp (-(1 / 4) * t ^ 2) := by
  have h1 := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num) (s := 2) (by norm_num)
  have h2 := integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)
  refine ((h1.const_mul a).add (h2.const_mul b)).congr (ae_of_all _ fun t => ?_)
  simp only [Pi.add_apply, Real.rpow_ofNat]
  ring

/-- **Quasi-powers theorem** with speed of convergence. Let `u` be analytic at `0` with `u(0) = 0`,
`u'(0) = μ` and `u''(0) = v > 0`, and let `r > 0` and `C` be real numbers. There is `K` such that,
for every `n ≥ 1` and every law `ν` whose moment generating function `M` is finite for real
`|t| < r` and satisfies `|M(s) exp (-n u(s))| ≤ C` for complex `|s| < r`, the distribution function
of `(x - μ n) / √(n v)` under `ν` is within `K / √n` of the standard normal one. -/
private theorem exists_quasi_power_bound {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 0)
    {μ v : ℝ} (h1 : deriv u 0 = μ) (h2 : deriv (deriv u) 0 = v) (hv : 0 < v) {r C : ℝ}
    (hr : 0 < r) : ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      (∀ t : ℝ, |t| < r → Integrable (fun x => Real.exp (t * x)) ν) →
      (∀ s : ℂ, ‖s‖ < r → ‖complexMGF id ν s * Complex.exp (-(n * u s))‖ ≤ C) →
      ∀ t : ℝ, |ν.real {x | (x - μ * n) / √(n * v) < t} - cdf (gaussianReal 0 1) t| ≤
        K / √n := by
  obtain ⟨Cs, hCs, hsmooth⟩ := exists_smoothing_bound
  obtain ⟨r₀, hr₀, C₃, hC₃, hud, hTaylor⟩ := exists_taylor_bound hu hu0
  rw [h1, h2] at hTaylor
  set r₁ := min r r₀
  have hr₁ : 0 < r₁ := lt_min hr hr₀
  set δ := min (r₁ / 2) (v / (4 * (C₃ + 1)))
  have hδ : 0 < δ := lt_min (half_pos hr₁) (by positivity)
  have hδr : δ < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hδC : C₃ * δ ≤ v / 4 := by
    have h3 : δ * (4 * (C₃ + 1)) ≤ v := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  set C₁ := (C + 1) / r₁ with hC₁
  let g : ℝ → ℝ := fun t => (C * (C₃ / v) * t ^ 2 + C₁) * Real.exp (-(1 / 4) * t ^ 2)
  have hg : Integrable g := integrable_majorant _ _
  refine ⟨Cs * ((∫ t, g t) + 1 / δ) / √v, fun n hn ν _ hint hb t => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set c := √(n * v) with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c ^ 2 = n * v := Real.sq_sqrt (by positivity)
  have hIoo : Ioo (-r) r ⊆ interior (integrableExpSet id ν) :=
    interior_maximal (fun t ht => hint t (abs_lt.mpr ht)) isOpen_Ioo
  -- the normalized transform is analytic, bounded and equal to `1` at `0`
  let R : ℂ → ℂ := fun s => complexMGF id ν s * Complex.exp (-(n * u s))
  have hR0 : R 0 = 1 := by simp [R, hu0, complexMGF]
  have hC : 1 ≤ C := by simpa [hR0, R] using hb 0 (by simpa using hr)
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hRd : DifferentiableOn ℂ R (Metric.ball 0 r₁) := by
    have h3 : DifferentiableOn ℂ (complexMGF id ν) (Metric.ball 0 r₁) := by
      refine differentiableOn_complexMGF.mono fun z hz => ?_
      exact hIoo (abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt
        ((mem_ball_zero_iff.mp hz).trans_le (min_le_left _ _))))
    exact h3.mul ((hud.mono (Metric.ball_subset_ball (min_le_right _ _))).const_mul _).neg.cexp
  have hR1 : ∀ s : ℂ, ‖s‖ < r₁ → ‖R s - 1‖ ≤ C₁ * ‖s‖ := by
    intro s hs
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hRd (R₂ := C + 1) (fun z hz => ?_)
      (mem_ball_zero_iff.mpr hs)
    · simpa [dist_eq_norm, hR0, hC₁] using h
    · rw [mem_closedBall_iff_norm, hR0]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      exact add_le_add_left (hb z ((mem_ball_zero_iff.mp hz).trans_le (min_le_left _ _))) _
  -- the normalized law
  have hmeas : Measurable fun x : ℝ => (x - μ * n) / c := by fun_prop
  set P := ν.map fun x : ℝ => (x - μ * n) / c with hP
  have hPp : IsProbabilityMeasure P := by rw [hP]; infer_instance
  have hPi : Integrable id P := by
    rw [hP, integrable_map_measure aestronglyMeasurable_id hmeas.aemeasurable]
    have h3 : Integrable id ν := (memLp_of_mem_interior_integrableExpSet
      (hIoo ⟨neg_lt_zero.mpr hr, hr⟩) 1).integrable le_rfl
    exact (h3.sub (integrable_const _)).div_const _
  have hQi : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  -- the two characteristic functions are close
  have hchar : ∀ τ ∈ Ioc 0 (δ * c), ‖charFun P τ - charFun (gaussianReal 0 1) τ‖ ≤
      τ * (g τ / c) := by
    intro τ hτ
    set s : ℂ := ((τ / c : ℝ) : ℂ) * Complex.I with hs
    have hsn : ‖s‖ = τ / c := by
      rw [hs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hτ.1.le hc0.le)]
    have hsδ : ‖s‖ ≤ δ := by rw [hsn, div_le_iff₀ hc0]; exact hτ.2
    set w := u s - (μ * s + v * s ^ 2 / 2) with hw
    have hwn : ‖(n : ℂ) * w‖ ≤ C₃ / v * τ ^ 2 * (τ / c) := by
      have h3 := hTaylor s ((hsδ.trans_lt hδr).trans_le (min_le_right _ _))
      rw [norm_mul, Complex.norm_natCast]
      calc (n : ℝ) * ‖w‖ ≤ n * (C₃ * ‖s‖ ^ 3) := by gcongr
        _ = C₃ * τ ^ 2 * (τ / c) * (n / c ^ 2) := by rw [hsn]; ring
        _ = C₃ / v * τ ^ 2 * (τ / c) := by
            rw [hc2]
            field_simp
    have hwn' : C₃ / v * τ ^ 2 * (τ / c) ≤ τ ^ 2 / 4 := by
      rw [← hsn]
      calc C₃ / v * τ ^ 2 * ‖s‖ ≤ C₃ / v * τ ^ 2 * δ := by gcongr
        _ = τ ^ 2 * (C₃ * δ / v) := by ring
        _ ≤ τ ^ 2 * (1 / 4) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [div_le_iff₀ hv]
            linarith
        _ = τ ^ 2 / 4 := by ring
    have hs2 : (n : ℂ) * v * s ^ 2 = -(τ : ℂ) ^ 2 := by
      have h3 : ((n : ℂ) * v) * (τ / c) ^ 2 = τ ^ 2 := by
        have : ((c : ℂ)) ^ 2 = n * v := by exact_mod_cast hc2
        have h4 : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
        rw [div_pow, ← this]
        field_simp
      rw [hs, mul_pow, Complex.I_sq]
      push_cast
      rw [← mul_assoc, h3]
      ring
    have e1 : charFun P τ = Complex.exp (-(τ ^ 2 / 2)) * (Complex.exp (n * w) * R s) := by
      have h3 : charFun P τ = Complex.exp (-(n * μ * s)) * complexMGF id ν s := by
        rw [hP, charFun_map_sub_div, ← hs]
        push_cast
        rw [mul_comm (μ : ℂ)]
      have h4 : complexMGF id ν s = Complex.exp (n * u s) * R s := by
        simp only [R]
        rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      have h5 : -(n * μ * s) + n * u s = -((τ : ℂ) ^ 2 / 2) + n * w := by
        rw [hw]
        linear_combination (1 / 2 : ℂ) * hs2
      calc charFun P τ = Complex.exp (-(n * μ * s) + n * u s) * R s := by
            rw [h3, h4, Complex.exp_add]
            ring
        _ = _ := by
            rw [h5, Complex.exp_add]
            ring
    have e2 : charFun (gaussianReal 0 1) τ = Complex.exp (-(τ ^ 2 / 2)) := by
      rw [charFun_gaussianReal]
      congr 1
      push_cast
      ring
    have e3 : ‖Complex.exp (-((τ : ℂ) ^ 2 / 2))‖ = Real.exp (-(τ ^ 2 / 2)) := by
      rw [show -((τ : ℂ) ^ 2 / 2) = ((-(τ ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
    rw [e1, e2, ← mul_sub_one, norm_mul, e3]
    have hRb : ‖R s‖ ≤ C := hb s ((hsδ.trans_lt hδr).trans_le (min_le_left _ _))
    have hR1s := hR1 s (hsδ.trans_lt hδr)
    rw [hsn] at hR1s
    exact exp_mul_norm_exp_mul_sub_one_le hwn hwn' hRb hR1s
  have hgn : ∀ τ, 0 ≤ g τ / c := fun τ => by
    have : 0 ≤ C := zero_le_one.trans hC
    positivity
  have h := hsmooth P (gaussianReal 0 1) hPi hQi 1 (δ * c) (fun τ => g τ / c) zero_le_one
    (by positivity) (fun x y => measureReal_Iio_gaussianReal_le) hgn (hg.div_const c) hchar t
  have e1 : ν.real {x | (x - μ * n) / c < t} = P.real (Iio t) := by
    rw [hP, map_measureReal_apply hmeas measurableSet_Iio]
    rfl
  have e2 : cdf (gaussianReal 0 1) t = (gaussianReal 0 1).real (Iio t) := by
    rw [measureReal_Iio_gaussianReal 0 t one_ne_zero]
    simp
  rw [e1, e2]
  refine h.trans_eq ?_
  rw [integral_div, hc, Real.sqrt_mul hn0.le]
  have h3 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have h4 : √v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  field_simp

/-! ### The dominant root -/

/-- Up to the square of `1 - x`, the discriminant is a product of two factors of the same shape. -/
private theorem aeval_discriminant_mul (lam r : ℕ) {x y p : ℝ} (hp : p ^ 2 = x ^ (lam - 1)) :
    MvPolynomial.aeval ![x, y] (discriminant lam r) * (1 - x) ^ 2 =
      ((1 - x) ^ 2 * (1 - x ^ 2 * y + (x ^ 2 * y) ^ r) - (x ^ 2 * y) ^ r * (1 + p) ^ 2) *
      ((1 - x) ^ 2 * (1 - x ^ 2 * y + (x ^ 2 * y) ^ r) - (x ^ 2 * y) ^ r * (1 - p) ^ 2) := by
  have hs : (∑ i ∈ Finset.range (lam - 1), x ^ i) * (1 - x) = 1 - p ^ 2 := by
    rw [hp]
    exact geom_sum_mul_neg x (lam - 1)
  simp only [discriminant, polyB, polyA, arcMonomial, map_sub, map_add, map_mul, map_pow, map_one,
    map_sum, map_ofNat, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize (x ^ 2 * y) ^ r = b
  generalize (∑ i ∈ Finset.range (lam - 1), x ^ i) = S at hs ⊢
  linear_combination (b * (2 * (1 - x) ^ 2 * (1 - x ^ 2 * y + b) + b * (S * (1 - x) +
    (1 - p ^ 2)))) * hs

private theorem aeval_discriminant_zero (lam : ℕ) {r : ℕ} (hr : 1 ≤ r) (y : ℝ) :
    MvPolynomial.aeval ![(0 : ℝ), y] (discriminant lam r) = 1 := by
  simp [discriminant, polyB, polyA, arcMonomial, zero_pow (by omega : r ≠ 0)]

/-- The factor of the discriminant that vanishes first. -/
private noncomputable def factor (lam r : ℕ) (y x : ℝ) : ℝ :=
  (1 - x) ^ 2 * (1 - x ^ 2 * y + (x ^ 2 * y) ^ r) - (x ^ 2 * y) ^ r * (1 + √x ^ (lam - 1)) ^ 2

private theorem continuous_factor (lam r : ℕ) (y : ℝ) : Continuous (factor lam r y) := by
  unfold factor
  fun_prop

private theorem aeval_discriminant_eq_zero_of_factor {lam r : ℕ} {x y : ℝ} (hx : 0 ≤ x)
    (hx1 : x < 1) (h : factor lam r y x = 0) :
    MvPolynomial.aeval ![x, y] (discriminant lam r) = 0 := by
  have h1 := aeval_discriminant_mul lam r (x := x) (y := y) (p := √x ^ (lam - 1))
    (by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx])
  rw [show (1 - x) ^ 2 * (1 - x ^ 2 * y + (x ^ 2 * y) ^ r) - (x ^ 2 * y) ^ r *
    (1 + √x ^ (lam - 1)) ^ 2 = factor lam r y x from rfl, h, zero_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hx1.ne'))

private theorem exists_factor_eq_zero {lam r : ℕ} (hr : 1 ≤ r) {y b : ℝ} (hb : 0 < b)
    (h : factor lam r y b < 0) : ∃ x ∈ Ioo 0 b, factor lam r y x = 0 := by
  have h0 : factor lam r y 0 = 1 := by simp [factor, zero_pow (by omega : r ≠ 0)]
  have := intermediate_value_Ioo' hb.le (continuous_factor lam r y).continuousOn
    (show (0 : ℝ) ∈ Ioo (factor lam r y b) (factor lam r y 0) from ⟨h, by rw [h0]; exact one_pos⟩)
  exact this

/-- **The dominant root.** For `y > 0` such that `ρ(y)` is a root of the discriminant, `x = ρ(y)`
satisfies `0 < x < 1`, `x² y < 1` and
`(1 - x)² (1 - x² y + (x² y)^r) = (x² y)^r (1 + x^{(λ - 1) / 2})²`. -/
private theorem rho_spec {lam r : ℕ} (hr : 1 ≤ r) {y : ℝ} (hy : 0 < y)
    (h : MvPolynomial.aeval ![rho lam r y, y] (discriminant lam r) = 0) :
    0 < rho lam r y ∧ rho lam r y < 1 ∧ rho lam r y ^ 2 * y < 1 ∧
      factor lam r y (rho lam r y) = 0 := by
  set S := {x : ℝ | 0 < x ∧ MvPolynomial.aeval ![x, y] (discriminant lam r) = 0}
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1.le⟩
  have hle : ∀ x, 0 < x → x < 1 → factor lam r y x = 0 → rho lam r y ≤ x := fun x hx hx1 hf =>
    csInf_le hbdd ⟨hx, aeval_discriminant_eq_zero_of_factor hx.le hx1 hf⟩
  have h0 : 0 < rho lam r y := by
    refine lt_of_le_of_ne (Real.sInf_nonneg fun x hx => hx.1.le) fun h0 => ?_
    rw [← h0, aeval_discriminant_zero lam hr] at h
    exact one_ne_zero h
  -- the factor is negative at the end of the interval on which `x ≤ 1` and `x² y ≤ 1`
  have hend : ∃ b, 0 < b ∧ b ≤ 1 ∧ b ^ 2 * y ≤ 1 ∧ factor lam r y b < 0 := by
    rcases le_or_gt y 1 with hy1 | hy1
    · refine ⟨1, one_pos, le_rfl, by simpa using hy1, ?_⟩
      simp only [factor, sub_self, one_pow, one_mul, Real.sqrt_one]
      have : 0 < y ^ r := pow_pos hy r
      nlinarith
    · have hs : 1 < √y := by rw [Real.lt_sqrt zero_le_one]; simpa using hy1
      have hs0 : 0 < √y := one_pos.trans hs
      have hb : (√y)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
      have hz : (√y)⁻¹ ^ 2 * y = 1 := by
        rw [inv_pow, Real.sq_sqrt hy.le, inv_mul_cancel₀ hy.ne']
      refine ⟨(√y)⁻¹, inv_pos.mpr hs0, hb.le, hz.le, ?_⟩
      have hp : 0 ≤ √(√y)⁻¹ ^ (lam - 1) := by positivity
      have hb0 : 0 < (√y)⁻¹ := inv_pos.mpr hs0
      simp only [factor, hz, one_pow, sub_self, zero_add, mul_one, one_mul]
      nlinarith
  obtain ⟨b, hb0, hb1, hbz, hb⟩ := hend
  obtain ⟨x, hx, hfx⟩ := exists_factor_eq_zero hr hb0 hb
  have hρb : rho lam r y < b := (hle x hx.1 (hx.2.trans_le hb1) hfx).trans_lt hx.2
  have hρ1 : rho lam r y < 1 := hρb.trans_le hb1
  refine ⟨h0, hρ1, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ hbz
    gcongr
  · have h1 := aeval_discriminant_mul lam r (x := rho lam r y) (y := y)
      (p := √(rho lam r y) ^ (lam - 1))
      (by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt h0.le])
    rw [h, zero_mul] at h1
    by_contra hne
    have h2 := (mul_eq_zero.mp h1.symm).resolve_left hne
    have hp : 0 ≤ √(rho lam r y) ^ (lam - 1) := by positivity
    have hz : 0 ≤ (rho lam r y ^ 2 * y) ^ r := by positivity
    have h3 : factor lam r y (rho lam r y) < 0 := by
      refine lt_of_le_of_ne ?_ hne
      unfold factor
      nlinarith [mul_nonneg hz hp]
    obtain ⟨x', hx', hfx'⟩ := exists_factor_eq_zero hr h0 h3
    exact (hle x' hx'.1 (hx'.2.trans hρ1) hfx').not_gt hx'.2

/-! ### The variance constant is positive -/

/-- First and second derivatives of a composition. -/
private theorem hasDerivAt_comp_twice {φ φ₁ ξ ξ₁ : ℝ → ℝ} {φ₂ ξ₂ s₀ : ℝ}
    (hφ : ∀ᶠ y in 𝓝 (ξ s₀), HasDerivAt φ (φ₁ y) y) (hφ₁ : HasDerivAt φ₁ φ₂ (ξ s₀))
    (hξ : ∀ᶠ s in 𝓝 s₀, HasDerivAt ξ (ξ₁ s) s) (hξ₁ : HasDerivAt ξ₁ ξ₂ s₀) :
    (∀ᶠ s in 𝓝 s₀, HasDerivAt (fun s => φ (ξ s)) (φ₁ (ξ s) * ξ₁ s) s) ∧
      HasDerivAt (fun s => φ₁ (ξ s) * ξ₁ s) (φ₂ * ξ₁ s₀ * ξ₁ s₀ + φ₁ (ξ s₀) * ξ₂) s₀ := by
  have hc : ContinuousAt ξ s₀ := hξ.self_of_nhds.continuousAt
  refine ⟨?_, (hφ₁.comp s₀ hξ.self_of_nhds).mul hξ₁⟩
  filter_upwards [hc.eventually hφ, hξ] with s h1 h2
  exact h1.comp s h2

/-- The function `log ((1 - z) / z ^ r)` of `ζ = log z`. -/
private noncomputable def leftSide (r : ℕ) (ζ : ℝ) : ℝ := Real.log (1 - Real.exp ζ) - r * ζ

/-- The derivative of `leftSide r`. -/
private noncomputable def leftSlope (r : ℕ) (ζ : ℝ) : ℝ := -Real.exp ζ / (1 - Real.exp ζ) - r

/-- The function `log ((1 + x ^ m) ^ 2 / (1 - x) ^ 2 - 1)` of `ξ = log x`. -/
private noncomputable def rightSide (m ξ : ℝ) : ℝ :=
  Real.log (Real.exp (m * ξ) + Real.exp ξ) + Real.log (2 + Real.exp (m * ξ) - Real.exp ξ) -
    2 * Real.log (1 - Real.exp ξ)

/-- The derivative of `rightSide m`. -/
private noncomputable def rightSlope (m ξ : ℝ) : ℝ :=
  (m * Real.exp (m * ξ) + Real.exp ξ) / (Real.exp (m * ξ) + Real.exp ξ) +
    (m * Real.exp (m * ξ) - Real.exp ξ) / (2 + Real.exp (m * ξ) - Real.exp ξ) +
    2 * (Real.exp ξ / (1 - Real.exp ξ))

private theorem hasDerivAt_leftSide (r : ℕ) {ζ : ℝ} (hζ : ζ < 0) :
    HasDerivAt (leftSide r) (leftSlope r ζ) ζ := by
  have h : 1 - Real.exp ζ ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr hζ)).ne'
  exact (((Real.hasDerivAt_exp ζ).const_sub 1).log h).sub
    (by simpa using (hasDerivAt_id ζ).const_mul (r : ℝ))

private theorem leftSlope_neg (r : ℕ) {ζ : ℝ} (hζ : ζ < 0) : leftSlope r ζ < 0 := by
  have h := sub_pos.mpr (Real.exp_lt_one_iff.mpr hζ)
  have h1 : 0 < Real.exp ζ / (1 - Real.exp ζ) := div_pos (Real.exp_pos ζ) h
  have h2 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rw [leftSlope, neg_div]
  linarith

/-- The slope of `leftSide r` has a negative derivative. -/
private theorem exists_hasDerivAt_leftSlope (r : ℕ) {ζ : ℝ} (hζ : ζ < 0) :
    ∃ q < 0, HasDerivAt (leftSlope r) q ζ := by
  have h := sub_pos.mpr (Real.exp_lt_one_iff.mpr hζ)
  have he := Real.hasDerivAt_exp ζ
  refine ⟨-(Real.exp ζ / (1 - Real.exp ζ) ^ 2),
    neg_lt_zero.mpr (div_pos (Real.exp_pos ζ) (pow_pos h 2)), ?_⟩
  refine ((he.fun_neg.div (he.const_sub 1) h.ne').sub_const (r : ℝ)).congr_deriv ?_
  rw [← neg_div]
  congr 1
  ring

private theorem hasDerivAt_exp_const_mul (m ξ : ℝ) :
    HasDerivAt (fun ξ : ℝ => Real.exp (m * ξ)) (m * Real.exp (m * ξ)) ξ := by
  simpa [mul_comm] using ((hasDerivAt_id ξ).const_mul m).exp

private theorem hasDerivAt_rightSide (m : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    HasDerivAt (rightSide m) (rightSlope m ξ) ξ := by
  have hx := Real.exp_pos ξ
  have hx1 := Real.exp_lt_one_iff.mpr hξ
  have hp := Real.exp_pos (m * ξ)
  have h0 := hasDerivAt_exp_const_mul m ξ
  have he := Real.hasDerivAt_exp ξ
  have h1 := (h0.fun_add he).log (by positivity)
  have h2 := ((h0.const_add 2).fun_sub he).log (by linarith)
  have h3 := ((he.const_sub 1).log (by linarith)).const_mul 2
  refine ((h1.fun_add h2).fun_sub h3).congr_deriv ?_
  rw [rightSlope]
  ring

private theorem rightSlope_pos {m ξ : ℝ} (hm : 0 ≤ m) (hξ : ξ < 0) : 0 < rightSlope m ξ := by
  have hx := Real.exp_pos ξ
  have hx1 := Real.exp_lt_one_iff.mpr hξ
  have hp := Real.exp_pos (m * ξ)
  rw [rightSlope]
  generalize Real.exp ξ = x at hx hx1 ⊢
  generalize Real.exp (m * ξ) = p at hp ⊢
  have h3 : 0 < (m * p + x) / (p + x) := by positivity
  have h4 : 0 ≤ m * p / (2 + p - x) := div_nonneg (by positivity) (by linarith)
  have h5 : x / (2 + p - x) ≤ x / (1 - x) :=
    div_le_div_of_nonneg_left hx.le (by linarith) (by linarith)
  have h6 : 0 < x / (1 - x) := div_pos hx (by linarith)
  rw [sub_div]
  linarith

/-- The slope of `rightSide m` has a nonnegative derivative. -/
private theorem exists_hasDerivAt_rightSlope (m : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    ∃ k ≥ 0, HasDerivAt (rightSlope m) k ξ := by
  have hx := Real.exp_pos ξ
  have hx1 := Real.exp_lt_one_iff.mpr hξ
  have hp := Real.exp_pos (m * ξ)
  have h0 := hasDerivAt_exp_const_mul m ξ
  have he := Real.hasDerivAt_exp ξ
  have h1 := ((h0.const_mul m).fun_add he).fun_div (h0.fun_add he) (by positivity)
  have h2 := ((h0.const_mul m).fun_sub he).fun_div ((h0.const_add 2).fun_sub he) (by linarith)
  have h3 := (he.fun_div (he.const_sub 1) (by linarith)).const_mul 2
  refine ⟨_, ?_, (h1.fun_add h2).fun_add h3⟩
  generalize Real.exp ξ = x at hx hx1 ⊢
  generalize Real.exp (m * ξ) = p at hp ⊢
  have ha : 0 < p + x := by positivity
  have hb : 0 < 2 + p - x := by linarith
  have hc : 0 < 1 - x := by linarith
  have e : ((m * (m * p) + x) * (p + x) - (m * p + x) * (m * p + x)) / (p + x) ^ 2 +
      ((m * (m * p) - x) * (2 + p - x) - (m * p - x) * (m * p - x)) / (2 + p - x) ^ 2 +
      2 * ((x * (1 - x) - x * -x) / (1 - x) ^ 2) =
      p * x * (m - 1) ^ 2 * (1 / (p + x) ^ 2 - 1 / (2 + p - x) ^ 2) +
        2 * m ^ 2 * p / (2 + p - x) ^ 2 +
        2 * x * (1 / (1 - x) ^ 2 - 1 / (2 + p - x) ^ 2) := by
    field_simp
    ring
  have h4 : 1 / (2 + p - x) ^ 2 ≤ 1 / (p + x) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha.le (by linarith) 2)
  have h5 : 1 / (2 + p - x) ^ 2 ≤ 1 / (1 - x) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hc.le (by linarith) 2)
  rw [ge_iff_le, e]
  have h6 := sub_nonneg.mpr h4
  have h7 := sub_nonneg.mpr h5
  positivity

/-- The equation of the dominant root `x` at `y = e^s`, in the coordinates `log x` and
`log (x² y) = s + 2 log x`. -/
private theorem leftSide_eq_rightSide {lam r : ℕ} {s x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hz : x ^ 2 * Real.exp s < 1) (h : factor lam r (Real.exp s) x = 0) :
    leftSide r (s + 2 * Real.log x) = rightSide (((lam - 1 : ℕ) : ℝ) / 2) (Real.log x) := by
  have hx : Real.exp (Real.log x) = x := Real.exp_log hx0
  have hp : Real.exp (((lam - 1 : ℕ) : ℝ) / 2 * Real.log x) = √x ^ (lam - 1) := by
    conv_rhs => rw [← hx]
    rw [← Real.exp_half, ← Real.exp_nat_mul]
    congr 1
    ring
  have hζ : Real.exp (s + 2 * Real.log x) = x ^ 2 * Real.exp s := by
    rw [Real.exp_add, two_mul, Real.exp_add, hx]
    ring
  have hz0 : 0 < Real.exp (s + 2 * Real.log x) := Real.exp_pos _
  have hp0 : 0 < √x ^ (lam - 1) := pow_pos (Real.sqrt_pos.mpr hx0) _
  rw [← hζ] at hz
  rw [factor, ← hζ] at h
  have h3 : (1 - x) ^ 2 * (1 - Real.exp (s + 2 * Real.log x)) =
      Real.exp (s + 2 * Real.log x) ^ r * ((√x ^ (lam - 1) + x) * (2 + √x ^ (lam - 1) - x)) := by
    linear_combination h
  have h4 := congrArg Real.log h3
  rw [Real.log_mul (pow_ne_zero 2 (by linarith)) (by linarith),
    Real.log_mul (pow_ne_zero r hz0.ne') (mul_ne_zero (by positivity) (by linarith)),
    Real.log_mul (by positivity) (by linarith), Real.log_pow, Real.log_pow, Real.log_exp] at h4
  rw [leftSide, rightSide, hx, hp]
  push_cast at h4
  linarith

/-- The two sides of `Q(s + 2 ξ(s)) = K(ξ(s))`, differentiated once and twice, force `V > 0`. Here
`Q₁, Q₂` are the first two derivatives of `Q`, `K₁, K₂` those of `K`, and `a, -V` those of `ξ`. -/
private theorem pos_of_second_order {Q₁ Q₂ K₁ K₂ a V : ℝ} (hQ₁ : Q₁ < 0) (hQ₂ : Q₂ < 0)
    (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) (h1 : Q₁ * (1 + 2 * a) = K₁ * a)
    (h2 : Q₂ * (1 + 2 * a) * (1 + 2 * a) + Q₁ * (2 * -V) = K₂ * a * a + K₁ * -V) : 0 < V := by
  by_contra hV
  have h3 : V * (K₁ - 2 * Q₁) = K₂ * a ^ 2 - Q₂ * (1 + 2 * a) ^ 2 := by linear_combination h2
  have h4 : V * (K₁ - 2 * Q₁) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hV) (by linarith)
  have h5 : 0 ≤ K₂ * a ^ 2 := by positivity
  have h6 : (1 + 2 * a) ^ 2 = 0 := by nlinarith [sq_nonneg (1 + 2 * a)]
  have h7 : 1 + 2 * a = 0 := by simpa using h6
  rw [h7, mul_zero] at h1
  have h8 : a = 0 := (mul_eq_zero.mp h1.symm).resolve_left hK₁.ne'
  rw [h8] at h7
  norm_num at h7

/-- **The variance constant is positive** when `ρ(y)` is a root of the discriminant for `y` near `1`
and `θ(s) = ρ(eˢ)` is twice differentiable at `0`. -/
private theorem arcVariance_pos {lam r : ℕ} (hr : 1 ≤ r)
    (h : ∀ᶠ s : ℝ in 𝓝 0,
      MvPolynomial.aeval ![rho lam r (Real.exp s), Real.exp s] (discriminant lam r) = 0)
    (h1 : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ (theta lam r) s)
    (h2 : DifferentiableAt ℝ (deriv (theta lam r)) 0) : 0 < arcVariance lam r := by
  set θ := theta lam r with hθ
  have hθs : ∀ᶠ s : ℝ in 𝓝 0, 0 < θ s ∧ θ s < 1 ∧ θ s ^ 2 * Real.exp s < 1 ∧
      factor lam r (Real.exp s) (θ s) = 0 := h.mono fun s hs => rho_spec hr (Real.exp_pos s) hs
  obtain ⟨hθ0, hθ1, hz1, -⟩ := hθs.self_of_nhds
  -- the logarithm of `θ` and its first two derivatives
  let ξ : ℝ → ℝ := fun s => Real.log (θ s)
  let ξ₁ : ℝ → ℝ := fun s => deriv θ s / θ s
  have hξ : ∀ᶠ s : ℝ in 𝓝 0, HasDerivAt ξ (ξ₁ s) s := by
    filter_upwards [hθs, h1] with s hs hs1
    exact hs1.hasDerivAt.log hs.1.ne'
  have hξ₁ : HasDerivAt ξ₁ (-arcVariance lam r) 0 := by
    refine (h2.hasDerivAt.div h1.self_of_nhds.hasDerivAt hθ0.ne').congr_deriv ?_
    rw [arcVariance, ← hθ]
    field_simp
    ring
  have hξ0 : ξ 0 < 0 := Real.log_neg hθ0 hθ1
  -- the same for the logarithm of `θ(s)² eˢ`
  let ζ : ℝ → ℝ := fun s => s + 2 * ξ s
  have hζ : ∀ᶠ s : ℝ in 𝓝 0, HasDerivAt ζ (1 + 2 * ξ₁ s) s := by
    filter_upwards [hξ] with s hs
    exact (hasDerivAt_id s).fun_add (hs.const_mul 2)
  have hζ₁ : HasDerivAt (fun s => 1 + 2 * ξ₁ s) (2 * -arcVariance lam r) 0 :=
    (hξ₁.const_mul 2).const_add 1
  have hζ0 : ζ 0 < 0 := by
    have : Real.exp (ζ 0) = θ 0 ^ 2 * Real.exp 0 := by
      simp only [ζ, ξ]
      rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log hθ0]
      ring
    rw [← Real.exp_lt_one_iff, this]
    exact hz1
  -- compare the derivatives of the two sides of the equation of the dominant root
  have heq : (fun s => leftSide r (ζ s)) =ᶠ[𝓝 0]
      fun s => rightSide (((lam - 1 : ℕ) : ℝ) / 2) (ξ s) :=
    hθs.mono fun s hs => leftSide_eq_rightSide hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  obtain ⟨q, hq, hq1⟩ := exists_hasDerivAt_leftSlope r hζ0
  obtain ⟨k, hk, hk1⟩ := exists_hasDerivAt_rightSlope (((lam - 1 : ℕ) : ℝ) / 2) hξ0
  obtain ⟨hL, hL2⟩ := hasDerivAt_comp_twice
    ((gt_mem_nhds hζ0).mono fun y hy => hasDerivAt_leftSide r hy) hq1 hζ hζ₁
  obtain ⟨hR, hR2⟩ := hasDerivAt_comp_twice
    ((gt_mem_nhds hξ0).mono fun y hy => hasDerivAt_rightSide _ hy) hk1 hξ hξ₁
  have e1 : (fun s => leftSlope r (ζ s) * (1 + 2 * ξ₁ s)) =ᶠ[𝓝 0]
      fun s => rightSlope (((lam - 1 : ℕ) : ℝ) / 2) (ξ s) * ξ₁ s := by
    filter_upwards [heq.eventuallyEq_nhds, hL, hR] with s hs hs1 hs2
    exact hs1.unique (hs2.congr_of_eventuallyEq hs)
  exact pos_of_second_order (leftSlope_neg r hζ0) hq (rightSlope_pos (by positivity) hξ0) hk
    e1.self_of_nhds ((hL2.congr_of_eventuallyEq e1.symm).unique hR2)

/-! ### Consequences of uniform coefficient asymptotics -/

/-- Near `1`, the functions `a n` are `c(y) p(n) ρ(y)⁻ⁿ` up to a relative error `K / n`, with
nonzero `c`, `p` and `ρ`. -/
private structure UniformAsymptotics (U : Set ℂ) (a : ℕ → ℂ → ℂ) (ρ c : ℂ → ℂ) (p : ℕ → ℂ) (K : ℝ)
    (N : ℕ) : Prop where
  mem_nhds : U ∈ 𝓝 1
  scale_ne : ∀ n, 1 ≤ n → p n ≠ 0
  const_ne : ∀ y ∈ U, c y ≠ 0
  root_ne : ∀ y ∈ U, ρ y ≠ 0
  bound : ∀ y ∈ U, ∀ n ≥ N, ‖a n y - c y * p n * (ρ y)⁻¹ ^ n‖ ≤
    K * ‖c y * p n * (ρ y)⁻¹ ^ n‖ / n

section UniformAsymptotics

variable {U : Set ℂ} {a : ℕ → ℂ → ℂ} {ρ c : ℂ → ℂ} {p : ℕ → ℂ} {K : ℝ} {N : ℕ}

/-- The ratio `e n y` of `a n y` to its main term is close to `1` for large `n`. -/
private theorem UniformAsymptotics.exists_ratio (h : UniformAsymptotics U a ρ c p K N) :
    ∃ e : ℕ → ℂ → ℂ, ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ y ∈ U, ∀ n ≥ N₁,
      a n y = c y * p n * (ρ y)⁻¹ ^ n * e n y ∧ ‖e n y - 1‖ ≤ |K| / n ∧ ‖e n y‖ ≤ 3 / 2 ∧
        1 / 2 ≤ ‖e n y‖ := by
  refine ⟨fun n y => a n y / (c y * p n * (ρ y)⁻¹ ^ n), max (max N 1) ⌈2 * |K|⌉₊,
    (le_max_right N 1).trans (le_max_left _ _), fun y hy n hn => ?_⟩
  have hnN : N ≤ n := ((le_max_left N 1).trans (le_max_left _ _)).trans hn
  have hn1 : 1 ≤ n := ((le_max_right N 1).trans (le_max_left _ _)).trans hn
  have hnK : 2 * |K| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hne : c y * p n * (ρ y)⁻¹ ^ n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (h.const_ne y hy) (h.scale_ne n hn1))
      (pow_ne_zero _ (inv_ne_zero (h.root_ne y hy)))
  have h1 : ‖a n y / (c y * p n * (ρ y)⁻¹ ^ n) - 1‖ ≤ |K| / n := by
    rw [div_sub_one hne, norm_div, div_le_iff₀ (norm_pos_iff.mpr hne)]
    refine (h.bound y hy n hnN).trans ?_
    rw [div_mul_eq_mul_div]
    gcongr
    exact le_abs_self K
  have h2 : |K| / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]
    linarith
  refine ⟨(mul_div_cancel₀ _ hne).symm, h1, ?_, ?_⟩
  · have h3 := norm_le_norm_add_norm_sub' (a n y / (c y * p n * (ρ y)⁻¹ ^ n)) 1
    rw [norm_one] at h3
    linarith
  · have h3 := norm_le_norm_add_norm_sub (a n y / (c y * p n * (ρ y)⁻¹ ^ n)) 1
    rw [norm_one] at h3
    linarith

/-- **The dominant singularity is analytic**, being near `1` a uniform limit of quotients of
consecutive coefficients. -/
private theorem UniformAsymptotics.analyticAt (h : UniformAsymptotics U a ρ c p K N)
    (ha : ∀ n, Differentiable ℂ (a n)) : AnalyticAt ℂ ρ 1 := by
  obtain ⟨e, N₁, hN₁, he⟩ := h.exists_ratio
  have he0 : ∀ y ∈ U, ∀ n ≥ N₁, e n y ≠ 0 := fun y hy n hn =>
    norm_pos_iff.mp (one_half_pos.trans_le (he y hy n hn).2.2.2)
  have hane : ∀ y ∈ U, ∀ n ≥ N₁, a n y ≠ 0 := by
    intro y hy n hn
    rw [(he y hy n hn).1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (h.const_ne y hy) (h.scale_ne n (hN₁.trans hn)))
      (pow_ne_zero _ (inv_ne_zero (h.root_ne y hy)))) (he0 y hy n hn)
  let G : ℕ → ℂ → ℂ := fun n y => a n y / a (n + 1) y * (p (n + 1) / p n)
  have hG : ∀ y ∈ U, ∀ n ≥ N₁, ‖G n y - ρ y‖ ≤ ‖ρ y‖ * (4 * |K| / n) := by
    intro y hy n hn
    have hn' : n + 1 ≥ N₁ := hn.trans n.le_succ
    obtain ⟨h1, h2, -⟩ := he y hy n hn
    obtain ⟨h1', h2', -, h3⟩ := he y hy (n + 1) hn'
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hN₁.trans hn
    have e1 : G n y - ρ y = ρ y * ((e n y - e (n + 1) y) / e (n + 1) y) := by
      have := h.scale_ne n (hN₁.trans hn)
      have := h.scale_ne (n + 1) (hN₁.trans hn')
      have := h.const_ne y hy
      have := h.root_ne y hy
      have := he0 y hy (n + 1) hn'
      simp only [G]
      rw [h1, h1', pow_succ]
      field_simp
    rw [e1, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_div, div_le_iff₀ (by linarith)]
    have h4 : |K| / ((n + 1 : ℕ) : ℝ) ≤ |K| / n := by
      gcongr
      exact_mod_cast n.le_succ
    calc ‖e n y - e (n + 1) y‖ = ‖(e n y - 1) - (e (n + 1) y - 1)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ |K| / n + |K| / n := (norm_sub_le _ _).trans (add_le_add h2 (h2'.trans h4))
      _ = 4 * |K| / n * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hlim0 : ∀ B : ℝ, Tendsto (fun n : ℕ => B / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat
  have hGd : ∀ n ≥ N₁, ∀ y ∈ U, DifferentiableAt ℂ (G n) y := fun n hn y hy =>
    ((ha n y).fun_div (ha (n + 1) y) (hane y hy (n + 1) (hn.trans n.le_succ))).mul_const _
  -- `ρ` is bounded near `1`
  obtain ⟨n₀, hn₀, hn₀'⟩ : ∃ n₀ ≥ N₁, 4 * |K| / (n₀ : ℝ) ≤ 1 / 2 :=
    ((eventually_ge_atTop N₁).and
      ((hlim0 (4 * |K|)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))).exists
  set M := ‖G n₀ 1‖ + 1
  have hev : ∀ᶠ y in 𝓝 (1 : ℂ), y ∈ U ∧ ‖G n₀ y‖ < M := (eventually_mem_set.mpr h.mem_nhds).and
    ((hGd n₀ hn₀ 1 (mem_of_mem_nhds h.mem_nhds)).continuousAt.norm.eventually_lt_const
      (lt_add_one _))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hρM : ∀ y ∈ Metric.ball 1 ε, ‖ρ y‖ ≤ 2 * M := by
    intro y hy
    have h1 := hG y (hball y hy).1 n₀ hn₀
    have h2 := norm_le_norm_add_norm_sub (G n₀ y) (ρ y)
    have h3 : ‖ρ y‖ * (4 * |K| / n₀) ≤ ‖ρ y‖ * (1 / 2) := by gcongr
    linarith [(hball y hy).2]
  -- the quotients converge uniformly near `1`
  have hlim : TendstoUniformlyOn G ρ atTop (Metric.ball 1 ε) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [(hlim0 (2 * M * (4 * |K|))).eventually_lt_const hη, eventually_ge_atTop N₁]
      with n hn hn1 y hy
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt ((hG y (hball y hy).1 n hn1).trans ?_) hn
    rw [← mul_div_assoc]
    gcongr
    exact hρM y hy
  exact (hlim.tendstoLocallyUniformlyOn.differentiableOn ((eventually_ge_atTop N₁).mono
    fun n hn y hy => (hGd n hn y (hball y hy).1).differentiableWithinAt)
    Metric.isOpen_ball).analyticAt (Metric.ball_mem_nhds 1 hε)

/-- For `s` near `0` and large `n`, the quotients `a n (eˢ) / a n 1` are bounded multiples of
`(ρ 1 / ρ (eˢ)) ^ n`. -/
private theorem UniformAsymptotics.exists_transform_bound (h : UniformAsymptotics U a ρ c p K N)
    (hc : ContinuousAt c 1) : ∃ r > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, a n 1 ≠ 0 ∧
      ∀ s : ℂ, ‖s‖ < r → ρ (Complex.exp s) ≠ 0 ∧
        ‖a n (Complex.exp s) / a n 1 * (ρ (Complex.exp s) / ρ 1) ^ n‖ ≤ 6 := by
  obtain ⟨e, N₁, hN₁, he⟩ := h.exists_ratio
  have h1U := mem_of_mem_nhds h.mem_nhds
  have hc1 : 0 < ‖c 1‖ := norm_pos_iff.mpr (h.const_ne 1 h1U)
  have hev : ∀ᶠ y in 𝓝 (1 : ℂ), y ∈ U ∧ ‖c y‖ < 2 * ‖c 1‖ :=
    (eventually_mem_set.mpr h.mem_nhds).and (hc.norm.eventually_lt_const (by linarith))
  have hexp : Tendsto Complex.exp (𝓝 0) (𝓝 1) := by
    simpa using (Complex.continuous_exp.tendsto 0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hexp.eventually hev)
  refine ⟨r, hr, N₁, fun n hn => ?_⟩
  have hpn := h.scale_ne n (hN₁.trans hn)
  obtain ⟨h1, -, -, h4⟩ := he 1 h1U n hn
  have h5 : e n 1 ≠ 0 := norm_pos_iff.mp (one_half_pos.trans_le h4)
  refine ⟨?_, fun s hs => ?_⟩
  · rw [h1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (h.const_ne 1 h1U) hpn)
      (pow_ne_zero _ (inv_ne_zero (h.root_ne 1 h1U)))) h5
  · obtain ⟨hyU, hyc⟩ := hball s (mem_ball_zero_iff.mpr hs)
    generalize Complex.exp s = y at hyU hyc ⊢
    refine ⟨h.root_ne y hyU, ?_⟩
    obtain ⟨h1', -, h6, -⟩ := he y hyU n hn
    have e1 : a n y / a n 1 * (ρ y / ρ 1) ^ n = c y * e n y / (c 1 * e n 1) := by
      rw [h1, h1', div_pow, inv_pow, inv_pow]
      have h7 := pow_ne_zero n (h.root_ne y hyU)
      have h8 := pow_ne_zero n (h.root_ne 1 h1U)
      have h9 := h.const_ne 1 h1U
      field_simp
    rw [e1, norm_div, norm_mul, norm_mul, div_le_iff₀ (by positivity)]
    calc ‖c y‖ * ‖e n y‖ ≤ 2 * ‖c 1‖ * (3 / 2) := by gcongr
      _ = 6 * (‖c 1‖ * (1 / 2)) := by ring
      _ ≤ 6 * (‖c 1‖ * ‖e n 1‖) := by gcongr

end UniformAsymptotics

/-! ### The law of the number of arcs -/

/-- The measure on `{0, …, n}` with weights proportional to `w`. -/
private noncomputable def law (w : ℕ → ℝ) (n : ℕ) : Measure ℝ :=
  ∑ l ∈ Finset.range (n + 1),
    ENNReal.ofReal (w l / ∑ k ∈ Finset.range (n + 1), w k) • Measure.dirac (l : ℝ)

section Law

variable {w : ℕ → ℝ} {n : ℕ} (hw : ∀ l, 0 ≤ w l) (hA : 0 < ∑ k ∈ Finset.range (n + 1), w k)

include hw hA

private theorem isProbabilityMeasure_law : IsProbabilityMeasure (law w n) := by
  refine ⟨?_⟩
  have h0 : ∀ l ∈ Finset.range (n + 1), 0 ≤ w l / ∑ k ∈ Finset.range (n + 1), w k :=
    fun l _ => div_nonneg (hw l) hA.le
  simp only [law, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg h0, ← Finset.sum_div, div_self hA.ne', ENNReal.ofReal_one]

omit hw hA in
private theorem integrable_law {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable f (law w n) :=
  integrable_finsetSum_measure.mpr fun _ _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

private theorem integral_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) : ∫ x, f x ∂law w n =
      ∑ l ∈ Finset.range (n + 1), (w l / ∑ k ∈ Finset.range (n + 1), w k) • f l := by
  rw [law, integral_finsetSum_measure fun l _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (div_nonneg (hw l) hA.le)]

private theorem measureReal_law {S : Set ℝ} (hS : MeasurableSet S) [DecidablePred (· ∈ S)] :
    (law w n).real S = (∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ => (l : ℝ) ∈ S), w l) /
      ∑ k ∈ Finset.range (n + 1), w k := by
  rw [← integral_indicator_one hS, integral_law hw hA, Finset.sum_div, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : (l : ℝ) ∈ S <;> simp [hl]

end Law

/-! ### Real and complex derivatives -/

/-- A complex analytic function with real values on the real axis near `0` has real derivatives
there. -/
private theorem deriv_ofReal_of_analyticAt {f : ℂ → ℂ} {θ : ℝ → ℝ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ᶠ s : ℝ in 𝓝 0, f s = θ s) :
    ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ θ s ∧ deriv f s = deriv θ s := by
  have hcast : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  filter_upwards [hcast.eventually hf.eventually_analyticAt, h.eventually_nhds] with s h1 h2
  have h3 : HasDerivAt (fun x : ℝ => f x) (deriv f s) s :=
    h1.differentiableAt.hasDerivAt.comp_ofReal
  have h4 : HasDerivAt (fun x : ℝ => (θ x : ℂ)) (deriv f s) s :=
    h3.congr_of_eventuallyEq (h2.mono fun x hx => hx.symm)
  have h5 : HasDerivAt θ (deriv f s).re s := by
    have h6 : HasDerivAt (fun x : ℝ => (f x).re) (deriv f s).re s :=
      h1.differentiableAt.hasDerivAt.real_of_complex
    exact h6.congr_of_eventuallyEq (h2.mono fun x hx => by simp [hx])
  refine ⟨h5.differentiableAt, ?_⟩
  rw [h5.deriv]
  exact h4.unique h5.ofReal_comp

/-- The function `log (f 0 / f)` is analytic at `0`; its first two derivatives there. -/
private theorem deriv_log_div {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 ≠ 0) :
    AnalyticAt ℂ (fun s => Complex.log (f 0 / f s)) 0 ∧
      deriv (fun s => Complex.log (f 0 / f s)) 0 = -(deriv f 0 / f 0) ∧
      deriv (deriv fun s => Complex.log (f 0 / f s)) 0 =
        (deriv f 0 / f 0) ^ 2 - deriv (deriv f) 0 / f 0 := by
  have h1 : AnalyticAt ℂ (fun s => f 0 / f s) 0 := analyticAt_const.div hf hf0
  have h2 : f 0 / f 0 ∈ Complex.slitPlane := by rw [div_self hf0]; exact Complex.one_mem_slitPlane
  have h3 : ∀ᶠ s in 𝓝 (0 : ℂ), deriv (fun s => Complex.log (f 0 / f s)) s =
      -(deriv f s / f s) := by
    filter_upwards [hf.eventually_analyticAt, hf.continuousAt.eventually_ne hf0,
      h1.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds h2)] with s hs1 hs2 hs3
    have h4 : HasDerivAt (fun s => f 0 / f s) (-(f 0 * deriv f s) / f s ^ 2) s := by
      have := (hasDerivAt_const s (f 0)).fun_div hs1.differentiableAt.hasDerivAt hs2
      simpa using this
    rw [(h4.clog hs3).deriv]
    field_simp
  refine ⟨h1.clog h2, h3.self_of_nhds, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq h3]
  have h5 := (hf.deriv.differentiableAt.hasDerivAt.fun_div hf.differentiableAt.hasDerivAt
    hf0).fun_neg
  rw [h5.deriv]
  field_simp
  ring

private theorem aeval_discriminant_ofReal (lam r : ℕ) (x y : ℝ) :
    MvPolynomial.aeval ![(x : ℂ), (y : ℂ)] (discriminant lam r) =
      ((MvPolynomial.aeval ![x, y] (discriminant lam r) : ℝ) : ℂ) := by
  simp [discriminant, polyB, polyA, arcMonomial]

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ArcCentralLimit

namespace WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ArcCentralLimit

/-- **Central limit theorem for the number of arcs** (Li–Reidys 2016, Theorem 9, equations (12)
and (13)): let `g ≥ 1`, `λ ≥ 1`, `r ≥ 1` and `λ ≤ r + 1`, and let `𝕐_{g,n}` be the number of
arcs of a uniformly random genus-`g` structure on `n` nucleotides. With `θ(s) = ρ(eˢ)`,
`μ = -θ'(0) / θ(0)` and `σ² = (θ'(0) / θ(0))² - θ''(0) / θ(0)`, the normalized variable
`(𝕐_{g,n} - μ n) / √(n σ²)` converges in distribution to the standard Gaussian law with speed
`O(n^{-1/2})`: there is `K` such that, for all large `n` and all real `t`,
`|P((𝕐_{g,n} - μ n) / √(n σ²) < t) - Φ(t)| ≤ K / √n`, where `Φ` is the distribution function of
`gaussianReal 0 1`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 4, Theorem 9, equations (12) and (13). -/
public theorem normalizedArcCDF_clt {g lam r : ℕ} (hg : 1 ≤ g) (hlam : 1 ≤ lam)
    (hr : 1 ≤ r) (hlr : lam ≤ r + 1) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ t : ℝ,
      |normalizedArcCDF g lam r n (arcMean lam r) (arcVariance lam r) t -
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t| ≤ K / Real.sqrt n := by
  obtain ⟨U, hU, ρ, -, c, hroot, hreal, -, -, -, hcc, hc, K, N, hK⟩ :=
    singular_expansion hg hlam hr hlr
  have h1U := mem_of_mem_nhds hU
  have hρ : ∀ y ∈ U, ρ y ≠ 0 := fun y hy h0 => by
    have := hroot y hy
    rw [h0] at this
    simp [discriminant, polyB, polyA, arcMonomial, zero_pow (by omega : r ≠ 0)] at this
  set p : ℕ → ℂ := fun n => (((n : ℝ) ^ ((6 * (g : ℝ) - 3) / 2) : ℝ) : ℂ)
  have hp0 : ∀ n, 1 ≤ n → p n ≠ 0 := fun n hn => by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos this _).ne'
  have hdiff : ∀ n, Differentiable ℂ fun y => coeffAt g lam r n y := fun n => by
    unfold coeffAt
    fun_prop
  have hasymp : UniformAsymptotics U (fun n y => coeffAt g lam r n y) ρ c p K N :=
    ⟨hU, hp0, hc, hρ, hK⟩
  have hρa : AnalyticAt ℂ ρ 1 := hasymp.analyticAt hdiff
  obtain ⟨R, hR, N₁, hN₁⟩ := hasymp.exists_transform_bound (hcc.continuousAt hU)
  -- the exponential change of variable
  set f : ℂ → ℂ := fun s => ρ (Complex.exp s) with hf
  have hfa : AnalyticAt ℂ f 0 := by
    refine AnalyticAt.comp (g := ρ) ?_ analyticAt_cexp
    rw [Complex.exp_zero]
    exact hρa
  have hf0 : f 0 = ρ 1 := by simp [hf]
  have hf0' : f 0 ≠ 0 := by rw [hf0]; exact hρ 1 h1U
  have hexpU : ∀ᶠ s : ℝ in 𝓝 0, ((Real.exp s : ℝ) : ℂ) ∈ U := by
    have : Tendsto (fun s : ℝ => ((Real.exp s : ℝ) : ℂ)) (𝓝 0) (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero, Complex.ofReal_one] using
        (Complex.continuous_ofReal.comp Real.continuous_exp).tendsto 0
    exact this.eventually (eventually_mem_set.mpr hU)
  have hfθ : ∀ᶠ s : ℝ in 𝓝 0, f s = theta lam r s := hexpU.mono fun s hs => by
    simp only [hf]
    rw [← Complex.ofReal_exp]
    exact hreal _ hs
  have hθ1 := deriv_ofReal_of_analyticAt hfa hfθ
  have hθ2 := deriv_ofReal_of_analyticAt hfa.deriv (hθ1.mono fun s hs => hs.2)
  have hdisc : ∀ᶠ s : ℝ in 𝓝 0,
      MvPolynomial.aeval ![rho lam r (Real.exp s), Real.exp s] (discriminant lam r) = 0 :=
    hexpU.mono fun s hs => by
      have := hroot _ hs
      rw [hreal _ hs, aeval_discriminant_ofReal] at this
      exact_mod_cast this
  have hV := arcVariance_pos hr hdisc (hθ1.mono fun s hs => hs.1) hθ2.self_of_nhds.1
  obtain ⟨hua, hu1, hu2⟩ := deriv_log_div hfa hf0'
  have e0 : f 0 = theta lam r 0 := by simpa using hfθ.self_of_nhds
  have e1 : deriv f 0 = deriv (theta lam r) 0 := by simpa using hθ1.self_of_nhds.2
  have e2 : deriv (deriv f) 0 = deriv (deriv (theta lam r)) 0 := by simpa using hθ2.self_of_nhds.2
  obtain ⟨K', hK'⟩ := exists_quasi_power_bound (C := 6) hua (by simp [div_self hf0'])
    (μ := arcMean lam r) (v := arcVariance lam r)
    (by rw [hu1, e1, e0, arcMean]; push_cast; ring)
    (by rw [hu2, e1, e2, e0, arcVariance]; push_cast; ring) hV hR
  refine ⟨K', ?_⟩
  filter_upwards [eventually_ge_atTop (max N₁ 1)] with n hn t
  obtain ⟨hn1, hn2⟩ := hN₁ n ((le_max_left _ _).trans hn)
  -- the law of the number of arcs
  let w : ℕ → ℝ := fun l => structureCount g lam r n l
  have hw : ∀ l, 0 ≤ w l := fun l => Nat.cast_nonneg _
  have hA1 : coeffAt g lam r n 1 = ((∑ k ∈ Finset.range (n + 1), w k : ℝ) : ℂ) := by
    simp [coeffAt, w]
  have hA : 0 < ∑ k ∈ Finset.range (n + 1), w k := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun l _ => hw l) fun h0 => hn1 ?_
    rw [hA1, ← h0, Complex.ofReal_zero]
  have hprob := isProbabilityMeasure_law hw hA
  have hmgf : ∀ s : ℂ, complexMGF id (law w n) s =
      coeffAt g lam r n (Complex.exp s) / coeffAt g lam r n 1 := by
    intro s
    rw [complexMGF, integral_law hw hA, hA1, coeffAt, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Complex.exp_nat_mul, Complex.real_smul]
    simp only [id, w]
    push_cast
    rw [mul_comm s]
    ring
  have h := hK' n ((le_max_right _ _).trans hn) (law w n) (fun _ _ => integrable_law _)
    (fun s hs => ?_) t
  · classical
    rw [measureReal_law hw hA (measurableSet_lt (by fun_prop) measurable_const)] at h
    convert h using 3
    simp only [normalizedArcCDF, w]
    rfl
  · obtain ⟨hs0, hs1⟩ := hn2 s hs
    have h3 : Complex.exp (-(n * Complex.log (f 0 / f s))) = (ρ (Complex.exp s) / ρ 1) ^ n := by
      rw [Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log (div_ne_zero hf0' hs0), hf0,
        ← inv_pow, inv_div]
    rw [hmgf, h3]
    exact hs1

end WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted
