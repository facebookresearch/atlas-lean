/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import MathlibExt.NumberTheory.SchinzelZassenhaus.CirclePSD
public import MathlibExt.NumberTheory.SchinzelZassenhaus.Defs
public import MathlibExt.NumberTheory.SchinzelZassenhaus.HedgehogEnergy.Radial

@[expose] public section

/-! # Logarithmic energy of measures on a hedgehog (Dubinin's theorem, energy form)

A hedgehog with `m` directions and spikes of length `≤ R` has transfinite diameter
`≤ R · 4^(-1/m)`; equivalently every measure on it has logarithmic energy
`≥ (mass)² (log 4 / m - log R)`. We prove the energy form for finite sums of weighted uniform
measures on radial segments (smeared point configurations), which is the class used for the
Fekete bound. Lean's convention `Real.log 0 = 0` makes the statement false for measures with
atoms, so some such restriction is needed.

The proof (following V. Dubinin's symmetrization argument as presented in V. Dimitrov,
*A proof of the Schinzel–Zassenhaus conjecture on polynomials*, arXiv:1912.12545) expands
`-log |z - w|` in the angular variable, writes the radial kernels `e^{-n |log x - log y|}` through
their Fourier transforms, compares with the `m`-fold symmetric rearrangement using
`circle_form_ge`, and bounds the symmetric energy by pushing forward with `z ↦ z ^ m` to a
segment of length `R ^ m`, whose energy is at least `(mass)² log (4 / R ^ m)`.
-/

/-! ### Fourier representation of `e^{-c |t|}`

`e^{-c |t|} = ∫ (c / π) cos (t ξ) / (c² + ξ²) dξ` for `c > 0` (Fourier inversion), and its
consequence for the kernel `e^{-c |a(x) - a(y)|}` integrated against a product of finite measures:
the result is `∫ (c / π) Re (φ(ξ) conj φ'(ξ)) / (c² + ξ²) dξ`, with `φ, φ'` the characteristic
functions of the push-forwards by `a`.
-/

namespace MathlibExt.NumberTheory.SchinzelZassenhaus.HedgehogEnergy


open MeasureTheory Complex FourierTransform in
private theorem fourier_exp_neg_abs {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕 (fun v : ℝ => ((Real.exp (-a * |v|) : ℝ) : ℂ)) w =
      ((2 * a / (a ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hR : ∀ v ∈ Set.Ioi (0 : ℝ), exp (↑(-2 * Real.pi * v * w) * I) •
      ((Real.exp (-a * |v|) : ℝ) : ℂ) = exp ((-(a : ℂ) - 2 * Real.pi * w * I) * v) := by
    intro v hv
    rw [abs_of_pos (Set.mem_Ioi.mp hv), smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hL : ∀ v ∈ Set.Iic (0 : ℝ), exp (↑(-2 * Real.pi * v * w) * I) •
      ((Real.exp (-a * |v|) : ℝ) : ℂ) = exp (((a : ℂ) - 2 * Real.pi * w * I) * v) := by
    intro v hv
    rw [abs_of_nonpos (Set.mem_Iic.mp hv), smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hre1 : (-(a : ℂ) - 2 * Real.pi * w * I).re < 0 := by simp; linarith
  have hre2 : 0 < ((a : ℂ) - 2 * Real.pi * w * I).re := by simp; linarith
  have iR : IntegrableOn (fun v : ℝ => exp (↑(-2 * Real.pi * v * w) * I) •
      ((Real.exp (-a * |v|) : ℝ) : ℂ)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hre1 0).congr_fun (fun v hv => (hR v hv).symm)
      measurableSet_Ioi
  have iL : IntegrableOn (fun v : ℝ => exp (↑(-2 * Real.pi * v * w) * I) •
      ((Real.exp (-a * |v|) : ℝ) : ℂ)) (Set.Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hre2 0).congr_fun (fun v hv => (hL v hv).symm)
      measurableSet_Iic
  rw [← intervalIntegral.integral_Iic_add_Ioi iL iR, setIntegral_congr_fun measurableSet_Ioi hR,
    setIntegral_congr_fun measurableSet_Iic hL, integral_exp_mul_complex_Ioi hre1,
    integral_exp_mul_complex_Iic hre2]
  have h1 : (a : ℂ) - 2 * Real.pi * w * I ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have h2 : -(a : ℂ) - 2 * Real.pi * w * I ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((a ^ 2 + (2 * Real.pi * w) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    norm_cast; positivity
  push_cast at h3 ⊢
  simp only [mul_zero, Complex.exp_zero]
  rw [div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
  ring_nf
  rw [Complex.I_sq]
  ring

open MeasureTheory in
private theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℝ => Real.exp (-a * |v|)) := by
  have h1 : IntegrableOn (fun v : ℝ => Real.exp (-a * |v|)) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic ha 0).congr_fun (fun v hv => by
      simp only [abs_of_nonpos (Set.mem_Iic.mp hv)]; ring_nf) measurableSet_Iic
  have h2 : IntegrableOn (fun v : ℝ => Real.exp (-a * |v|)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).congr_fun (fun v hv => by
      simp only [abs_of_pos (Set.mem_Ioi.mp hv)]) measurableSet_Ioi
  have := h1.union h2
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at this

open MeasureTheory in
private theorem integrable_inv_sq_add_sq {a : ℝ} (ha : 0 < a) (c : ℝ) (hc : c ≠ 0) :
    Integrable (fun w : ℝ => 1 / (a ^ 2 + (c * w) ^ 2)) := by
  have h := (integrable_inv_one_add_sq.comp_mul_left' (R := c / a)
    (div_ne_zero hc ha.ne')).const_mul (1 / a ^ 2)
  refine h.congr (Filter.Eventually.of_forall fun w => ?_)
  field_simp

open MeasureTheory Complex FourierTransform in
/-- The Fourier representation `e^{-a |t|} = ∫ (a / π) cos (t ξ) / (a² + ξ²) dξ` (`a > 0`). -/
private theorem exp_neg_abs_eq_integral {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Real.exp (-a * |t|) = ∫ ξ : ℝ, a / Real.pi / (a ^ 2 + ξ ^ 2) * Real.cos (t * ξ) := by
  set f : ℝ → ℂ := fun v => ((Real.exp (-a * |v|) : ℝ) : ℂ) with hf
  have hfc : Continuous f := by fun_prop
  have hfi : Integrable f := (integrable_exp_neg_mul_abs ha).ofReal
  have hFf : 𝓕 f = fun w : ℝ => ((2 * a / (a ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ) := by
    funext w; exact fourier_exp_neg_abs ha w
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hgi : Integrable (fun w : ℝ => 2 * a / (a ^ 2 + (2 * Real.pi * w) ^ 2)) := by
    have := (integrable_inv_sq_add_sq ha (2 * Real.pi) hpi).const_mul (2 * a)
    refine this.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only; ring
  have hinv := congrFun (hfc.fourierInv_fourier_eq hfi (by rw [hFf]; exact hgi.ofReal)) t
  rw [hFf, Real.fourierInv_eq'] at hinv
  have hre := congrArg Complex.re hinv
  simp only [hf, Complex.ofReal_re] at hre
  rw [← hre]
  have hint : Integrable (fun w : ℝ => exp (↑(2 * Real.pi * inner ℝ w t) * I) •
      ((2 * a / (a ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ)) := by
    refine (hgi.ofReal (𝕜 := ℂ)).bdd_mul (c := 1) ?_ ?_
    · fun_prop
    · exact Filter.Eventually.of_forall fun w => by
        rw [Complex.norm_exp_ofReal_mul_I]
  have hre2 := integral_re hint
  simp only [RCLike.re_to_complex] at hre2
  rw [← hre2]
  have hsub : ∀ w : ℝ, (exp (↑(2 * Real.pi * inner ℝ w t) * I) •
      ((2 * a / (a ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ)).re =
      (fun ξ : ℝ => 2 * a / (a ^ 2 + ξ ^ 2) * Real.cos (t * ξ)) (2 * Real.pi * w) := by
    intro w
    simp only [smul_eq_mul]
    rw [mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have : inner ℝ w t = w * t := by simp [mul_comm]
    rw [this]
    ring_nf
  simp_rw [hsub]
  have key := Measure.integral_comp_mul_left
    (fun ξ : ℝ => 2 * a / (a ^ 2 + ξ ^ 2) * Real.cos (t * ξ)) (2 * Real.pi)
  rw [key, smul_eq_mul, ← integral_const_mul]
  congr 1
  funext ξ
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  field_simp

private theorem norm_mul_le_one_of_abs_le_one {x y : ℝ} (hx : |x| ≤ 1)
    (hy : |y| ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_mul]
  simpa using mul_le_mul hx hy (abs_nonneg _) zero_le_one

open MeasureTheory Complex in
/-- The characteristic function `ξ ↦ ∫ e^{i ξ a(x)} dλ(x)` of the push-forward of `λ` by `a`. -/
private noncomputable def charF {X : Type*} [MeasurableSpace X] (lam : Measure X) (a : X → ℝ)
    (ξ : ℝ) : ℂ :=
  ∫ x, exp ((ξ * a x : ℝ) * I) ∂lam

open MeasureTheory Complex in
private theorem charF_re {X : Type*} [MeasurableSpace X] (lam : Measure X) [IsFiniteMeasure lam]
    {a : X → ℝ} (ha : Measurable a) (ξ : ℝ) :
    (charF lam a ξ).re = ∫ x, Real.cos (ξ * a x) ∂lam := by
  have hi : Integrable (fun x => exp ((ξ * a x : ℝ) * I)) lam := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_exp_ofReal_mul_I]
  have := integral_re hi
  simp only [RCLike.re_to_complex, exp_ofReal_mul_I_re] at this
  rw [charF, ← this]

open MeasureTheory Complex in
private theorem charF_im {X : Type*} [MeasurableSpace X] (lam : Measure X) [IsFiniteMeasure lam]
    {a : X → ℝ} (ha : Measurable a) (ξ : ℝ) :
    (charF lam a ξ).im = ∫ x, Real.sin (ξ * a x) ∂lam := by
  have hi : Integrable (fun x => exp ((ξ * a x : ℝ) * I)) lam := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_exp_ofReal_mul_I]
  have := integral_im hi
  simp only [RCLike.im_to_complex, exp_ofReal_mul_I_im] at this
  rw [charF, ← this]

open MeasureTheory Complex in
private theorem norm_charF_le {X : Type*} [MeasurableSpace X] (lam : Measure X) (a : X → ℝ)
    (ξ : ℝ) : ‖charF lam a ξ‖ ≤ (lam Set.univ).toReal := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_exp_ofReal_mul_I, integral_const, smul_eq_mul, mul_one, Measure.real]
  rfl

open MeasureTheory Complex in
private theorem integral_cos_sub_eq {X : Type*} [MeasurableSpace X] (lam lam' : Measure X)
    [IsFiniteMeasure lam] [IsFiniteMeasure lam'] {a : X → ℝ} (ha : Measurable a) (ξ : ℝ) :
    ∫ p, Real.cos ((a p.1 - a p.2) * ξ) ∂(lam.prod lam') =
      (charF lam a ξ * (starRingEnd ℂ) (charF lam' a ξ)).re := by
  have hexp : ∀ p : X × X, Real.cos ((a p.1 - a p.2) * ξ) =
      Real.cos (ξ * a p.1) * Real.cos (ξ * a p.2) +
        Real.sin (ξ * a p.1) * Real.sin (ξ * a p.2) := by
    intro p; rw [← Real.cos_sub]; ring_nf
  simp_rw [hexp]
  have h1 : Integrable (fun p : X × X => Real.cos (ξ * a p.1) * Real.cos (ξ * a p.2))
      (lam.prod lam') := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    exact norm_mul_le_one_of_abs_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
  have h2 : Integrable (fun p : X × X => Real.sin (ξ * a p.1) * Real.sin (ξ * a p.2))
      (lam.prod lam') := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    exact norm_mul_le_one_of_abs_le_one (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
  rw [integral_add h1 h2,
    integral_prod_mul (f := fun x => Real.cos (ξ * a x)) (g := fun x => Real.cos (ξ * a x)),
    integral_prod_mul (f := fun x => Real.sin (ξ * a x)) (g := fun x => Real.sin (ξ * a x)),
    mul_re, conj_re, conj_im, charF_re _ ha, charF_re _ ha, charF_im _ ha, charF_im _ ha]
  ring

open MeasureTheory Complex in
/-- **Fourier representation of the kernel `e^{-c |a(x) - a(y)|}`** against a product measure. -/
private theorem integral_exp_neg_abs_sub_eq {X : Type*} [MeasurableSpace X] (lam lam' : Measure X)
    [IsFiniteMeasure lam] [IsFiniteMeasure lam'] {a : X → ℝ} (ha : Measurable a) {c : ℝ}
    (hc : 0 < c) :
    ∫ p, Real.exp (-c * |a p.1 - a p.2|) ∂(lam.prod lam') =
      ∫ ξ, c / Real.pi / (c ^ 2 + ξ ^ 2) *
        (charF lam a ξ * (starRingEnd ℂ) (charF lam' a ξ)).re := by
  simp_rw [exp_neg_abs_eq_integral hc]
  have hk : Integrable (fun ξ : ℝ => c / Real.pi / (c ^ 2 + ξ ^ 2)) := by
    have := (integrable_inv_sq_add_sq hc 1 one_ne_zero).const_mul (c / Real.pi)
    refine this.congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [one_mul]; ring
  have hint : Integrable (Function.uncurry fun (p : X × X) (ξ : ℝ) =>
      c / Real.pi / (c ^ 2 + ξ ^ 2) * Real.cos ((a p.1 - a p.2) * ξ))
      ((lam.prod lam').prod volume) := by
    have hb := Integrable.mul_prod (integrable_const (1 : ℝ) (μ := lam.prod lam')) hk
    refine hb.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
    · have h1 : Measurable fun q : (X × X) × ℝ => a q.1.1 :=
        ha.comp (measurable_fst.comp measurable_fst)
      have h2 : Measurable fun q : (X × X) × ℝ => a q.1.2 :=
        ha.comp (measurable_snd.comp measurable_fst)
      have : Measurable (Function.uncurry fun (p : X × X) (ξ : ℝ) =>
          c / Real.pi / (c ^ 2 + ξ ^ 2) * Real.cos ((a p.1 - a p.2) * ξ)) := by
        change Measurable fun q : (X × X) × ℝ =>
          c / Real.pi / (c ^ 2 + q.2 ^ 2) * Real.cos ((a q.1.1 - a q.1.2) * q.2)
        fun_prop
      exact this.aestronglyMeasurable
    · simp only [one_mul]
      change ‖c / Real.pi / (c ^ 2 + q.2 ^ 2) * Real.cos ((a q.1.1 - a q.1.2) * q.2)‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (by simpa using Real.abs_cos_le_one _)
  rw [integral_integral_swap hint]
  congr 1
  funext ξ
  rw [integral_const_mul, integral_cos_sub_eq lam lam' ha ξ]

end MathlibExt.NumberTheory.SchinzelZassenhaus.HedgehogEnergy

/-! ### Angular comparison through the circle inequality

The angular part `∑_n (1/n) cos (n (θ_k - θ_l)) ∫∫ e^{-n |log x - log y|}` of the energy of a
measure on `m` rays is written, by the Fourier representation of `e^{-n|t|}`, as
`∫ ∑_n w_n(ξ) ∑_{k,l} Re (φ_k conj φ_l) cos (n (θ_k - θ_l)) dξ` with `w_n(ξ) = 1/(n² + ξ²)`.
The circle inequality `circle_form_ge`, applied for each `ξ` to truncations in `n`, bounds it
below by the same expression for the `m`-fold symmetric rearrangement.
-/

namespace MathlibExt.NumberTheory.SchinzelZassenhaus.HedgehogEnergy


open MeasureTheory

private theorem integrable_tsum_of_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} (hf0 : ∀ n x, 0 ≤ f n x) (hfm : ∀ n, Measurable (f n))
    (hfi : ∀ n, Integrable (f n) μ) (hs : Summable fun n => ∫ x, f n x ∂μ)
    (hsx : ∀ x, Summable fun n => f n x) :
    Integrable (fun x => ∑' n, f n x) μ ∧ ∫ x, ∑' n, f n x ∂μ = ∑' n, ∫ x, f n x ∂μ := by
  have hint : Integrable (fun x => ∑' n, f n x) μ := by
    refine ⟨(Measurable.tsum hfm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => tsum_nonneg (hf0 · x))]
    simp_rw [ENNReal.ofReal_tsum_of_nonneg (hf0 · _) (hsx _)]
    rw [lintegral_tsum fun n => (hfm n).ennreal_ofReal.aemeasurable]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hfi _)
      (Filter.Eventually.of_forall (hf0 _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hf0 n)) hs]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, (integral_tsum_of_summable_integral_norm hfi ?_).symm⟩
  refine hs.congr fun n => ?_
  congr 1; funext x; rw [Real.norm_eq_abs, abs_of_nonneg (hf0 n x)]

open MeasureTheory Complex

private theorem continuous_charF {X : Type*} [MeasurableSpace X] (lam : Measure X)
    [IsFiniteMeasure lam] {a : X → ℝ} (ha : Measurable a) : Continuous (charF lam a) := by
  unfold charF
  refine continuous_of_dominated (bound := fun _ => 1) (fun ξ => ?_) (fun ξ => ?_)
    (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
  · fun_prop
  · exact Filter.Eventually.of_forall fun x => by rw [norm_exp_ofReal_mul_I]
  · fun_prop

/-- The weight `1 / (c² + ξ²)`. -/
private noncomputable def wgt (c ξ : ℝ) : ℝ := 1 / (c ^ 2 + ξ ^ 2)

private theorem wgt_nonneg (c ξ : ℝ) : 0 ≤ wgt c ξ := by unfold wgt; positivity

private theorem integrable_wgt {c : ℝ} (hc : 0 < c) : Integrable (wgt c) := by
  have := (integrable_inv_sq_add_sq hc 1 one_ne_zero)
  refine this.congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp [wgt]

private theorem integrable_wgt_mul {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g)
    {B : ℝ} (hb : ∀ ξ, |g ξ| ≤ B) : Integrable (fun ξ => wgt c ξ * g ξ) := by
  refine ((integrable_wgt hc).mul_const B).mono' ((integrable_wgt hc).1.mul hg)
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wgt_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (hb ξ) (wgt_nonneg _ _)

private theorem integral_wgt_re {X : Type*} [MeasurableSpace X] (lam lam' : Measure X)
    [IsFiniteMeasure lam] [IsFiniteMeasure lam'] {a : X → ℝ} (ha : Measurable a) {c : ℝ}
    (hc : 0 < c) :
    ∫ ξ, wgt c ξ * (charF lam a ξ * (starRingEnd ℂ) (charF lam' a ξ)).re =
      Real.pi / c * ∫ p, Real.exp (-c * |a p.1 - a p.2|) ∂(lam.prod lam') := by
  rw [integral_exp_neg_abs_sub_eq lam lam' ha hc, ← integral_const_mul]
  congr 1; funext ξ
  unfold wgt
  field_simp

open MeasureTheory Complex

private theorem wgt_le (c ξ : ℝ) (hc : 0 < c) : wgt c ξ ≤ 1 / c ^ 2 := by
  unfold wgt
  gcongr
  nlinarith [sq_nonneg ξ]

private theorem summable_wgt_shift (ξ : ℝ) (N : ℕ) :
    Summable (fun n : ℕ => wgt (((n + N : ℕ) : ℝ) + 1) ξ) := by
  have hs : Summable (fun n : ℕ => 1 / (((n + N : ℕ) : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff (N + 1)).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine this.congr fun n => ?_
    push_cast; ring_nf
  refine Summable.of_nonneg_of_le (fun n => wgt_nonneg _ _) (fun n => wgt_le _ _ ?_) hs
  positivity

/-- The quadratic form `∑_{k,l} Re (c_k conj c_l) cos (n (θ_k - θ_l))`. -/
private noncomputable def qform {m : ℕ} (θ : Fin m → ℝ) (c : Fin m → ℂ) (n : ℝ) : ℝ :=
  ∑ k, ∑ l, (c k * (starRingEnd ℂ) (c l)).re * Real.cos (n * (θ k - θ l))

private theorem abs_qform_le {m : ℕ} (θ : Fin m → ℝ) (c : Fin m → ℂ) (n : ℝ) :
    |qform θ c n| ≤ (∑ k, ‖c k‖) ^ 2 := by
  unfold qform
  rw [sq, Finset.sum_mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  calc |(c k * (starRingEnd ℂ) (c l)).re| * |Real.cos (n * (θ k - θ l))|
      ≤ ‖c k * (starRingEnd ℂ) (c l)‖ * 1 :=
        mul_le_mul (Complex.abs_re_le_norm _) (Real.abs_cos_le_one _) (abs_nonneg _)
          (norm_nonneg _)
    _ = ‖c k‖ * ‖c l‖ := by rw [mul_one, norm_mul, Complex.norm_conj]

/-- Truncated circle inequality: for `m ≥ 1` angles pairwise incongruent modulo `2π`, `c ∈ ℂ^m`,
`ξ ≠ 0` and `N`, the left side of `circle_form_ge` minus the tail
`(∑_{n ≥ N + 1} wgt n ξ) (∑ₖ ‖cₖ‖)²` is at most `∑_{n = 1}^{N} wgt n ξ · qform θ c n`. -/
private theorem trunc_circle_ge (m : ℕ) (hm : 0 < m) (θ : Fin m → ℝ)
    (hθ : ∀ i j, i ≠ j → ∀ k : ℤ, θ i - θ j ≠ 2 * Real.pi * k) (c : Fin m → ℂ) {ξ : ℝ}
    (hξ : ξ ≠ 0) (N : ℕ) :
    (∑' l : ℕ, wgt ((l + 1 : ℝ) * m) ξ) * ‖∑ k, c k‖ ^ 2 -
        (∑' n : ℕ, wgt (((n + N : ℕ) : ℝ) + 1) ξ) * (∑ k, ‖c k‖) ^ 2 ≤
      ∑ n ∈ Finset.range N, wgt ((n : ℝ) + 1) ξ * qform θ c ((n : ℝ) + 1) := by
  have hcirc := circle_form_ge m hm θ hθ |ξ| (abs_pos.mpr hξ) c
  simp only [sq_abs] at hcirc
  set f : ℕ → ℝ := fun n => wgt ((n : ℝ) + 1) ξ * qform θ c ((n : ℝ) + 1) with hf
  have hg : ∀ k l, HasSum (fun n : ℕ => (c k * (starRingEnd ℂ) (c l)).re *
      (Real.cos ((n + 1 : ℝ) * (θ k - θ l)) / ((n + 1 : ℝ) ^ 2 + ξ ^ 2)))
      ((c k * (starRingEnd ℂ) (c l)).re *
        ∑' n : ℕ, Real.cos ((n + 1 : ℝ) * (θ k - θ l)) / ((n + 1 : ℝ) ^ 2 + ξ ^ 2)) := by
    intro k l
    refine (Summable.hasSum ?_).mul_left _
    refine Summable.of_norm_bounded (summable_wgt_shift ξ 0) fun n => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ 2 + ξ ^ 2)]
    simp only [wgt, Nat.add_zero]
    rw [div_le_div_iff_of_pos_right (by positivity)]
    exact Real.abs_cos_le_one _
  have hP : HasSum f (∑ k, ∑ l, (c k * (starRingEnd ℂ) (c l)).re *
      ∑' n : ℕ, Real.cos ((n + 1 : ℝ) * (θ k - θ l)) / ((n + 1 : ℝ) ^ 2 + ξ ^ 2)) := by
    have := hasSum_sum fun k (_ : k ∈ Finset.univ) =>
      hasSum_sum fun l (_ : l ∈ Finset.univ) => hg k l
    convert this using 1
    funext n
    simp only [hf, qform, wgt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hsplit := hP.summable.sum_add_tsum_nat_add N
  rw [hP.tsum_eq] at hsplit
  have htail : ∑' n : ℕ, f (n + N) ≤
      (∑' n : ℕ, wgt (((n + N : ℕ) : ℝ) + 1) ξ) * (∑ k, ‖c k‖) ^ 2 := by
    rw [← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff N).mpr hP.summable)
      ((summable_wgt_shift ξ N).mul_right _)
    simp only [hf]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (wgt_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (abs_qform_le θ c _) (wgt_nonneg _ _)
  have hL : (∑' l : ℕ, wgt ((l + 1 : ℝ) * m) ξ) =
      ∑' l : ℕ, 1 / (((l + 1 : ℝ) * m) ^ 2 + ξ ^ 2) := rfl
  rw [hL]
  linarith

open MeasureTheory Complex

private theorem measurable_qform {m : ℕ} (θ : Fin m → ℝ) (ν : Fin m → Measure ℝ)
    [∀ k, IsFiniteMeasure (ν k)] (n : ℝ) :
    Continuous fun ξ => qform θ (fun k => charF (ν k) Real.log ξ) n := by
  unfold qform
  have := fun j => continuous_charF (ν j) Real.measurable_log
  fun_prop

private theorem integrable_wgt_qform {m : ℕ} (θ : Fin m → ℝ) (ν : Fin m → Measure ℝ)
    [∀ k, IsFiniteMeasure (ν k)] {c : ℝ} (hc : 0 < c) (n : ℝ) :
    Integrable fun ξ => wgt c ξ * qform θ (fun k => charF (ν k) Real.log ξ) n :=
  integrable_wgt_mul hc (measurable_qform θ ν n).aestronglyMeasurable (fun ξ =>
    (abs_qform_le θ _ n).trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.sum_le_sum fun k _ => norm_charF_le (ν k) Real.log ξ) 2))

private theorem integral_wgt_qform {m : ℕ} (θ : Fin m → ℝ) (ν : Fin m → Measure ℝ)
    [∀ k, IsFiniteMeasure (ν k)] {c : ℝ} (hc : 0 < c) :
    ∫ ξ, wgt c ξ * qform θ (fun k => charF (ν k) Real.log ξ) c =
      Real.pi / c * ∑ k, ∑ l, Real.cos (c * (θ k - θ l)) *
        ∫ p, radialKernel c p ∂((ν k).prod (ν l)) := by
  have hcont := fun k => continuous_charF (ν k) Real.measurable_log
  have hint : ∀ k l, Integrable fun ξ => wgt c ξ *
      ((charF (ν k) Real.log ξ * (starRingEnd ℂ) (charF (ν l) Real.log ξ)).re *
        Real.cos (c * (θ k - θ l))) := by
    intro k l
    refine integrable_wgt_mul hc (by fun_prop) (B := (ν k Set.univ).toReal * (ν l Set.univ).toReal)
      fun ξ => ?_
    rw [abs_mul]
    calc _ ≤ ‖charF (ν k) Real.log ξ * (starRingEnd ℂ) (charF (ν l) Real.log ξ)‖ * 1 :=
          mul_le_mul (Complex.abs_re_le_norm _) (Real.abs_cos_le_one _) (abs_nonneg _)
            (norm_nonneg _)
      _ ≤ _ := by
          rw [mul_one, norm_mul, Complex.norm_conj]
          exact mul_le_mul (norm_charF_le _ _ _) (norm_charF_le _ _ _) (norm_nonneg _)
            ENNReal.toReal_nonneg
  unfold qform
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hint k l]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := integral_wgt_re (ν k) (ν l) Real.measurable_log hc
  have e : ∀ ξ, wgt c ξ * ((charF (ν k) Real.log ξ * (starRingEnd ℂ)
      (charF (ν l) Real.log ξ)).re * Real.cos (c * (θ k - θ l))) =
      Real.cos (c * (θ k - θ l)) * (wgt c ξ * (charF (ν k) Real.log ξ * (starRingEnd ℂ)
      (charF (ν l) Real.log ξ)).re) := fun ξ => by ring
  simp_rw [e]
  rw [integral_const_mul, this]
  simp only [radialKernel]
  ring

open MeasureTheory Complex ENNReal

private theorem qform_zero_angles {m : ℕ} (c : Fin m → ℂ) (n : ℝ) :
    qform (fun _ => (0 : ℝ)) c n = ‖∑ k, c k‖ ^ 2 := by
  unfold qform
  simp only [sub_self, mul_zero, Real.cos_zero, mul_one]
  rw [← Complex.ofReal_re (‖∑ k, c k‖ ^ 2)]
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Complex.re_sum]
  simp only [Complex.re_sum]

private theorem summable_wgt_mul (ξ : ℝ) {m : ℕ} (hm : 0 < m) :
    Summable (fun l : ℕ => wgt ((l + 1 : ℝ) * m) ξ) := by
  refine Summable.of_nonneg_of_le (fun n => wgt_nonneg _ _) (fun l => ?_) (summable_wgt_shift ξ 0)
  simp only [wgt, Nat.add_zero]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  gcongr
  nlinarith

variable {C : ℝ≥0∞} {R : ℝ}

/-- The symmetric side: `∫ (∑_l w_{(l+1) m}) |∑ φ_k|² dξ` in terms of the radial kernels. -/
private theorem integral_L_eq {m : ℕ} (hm : 0 < m) (ν : Fin m → Measure ℝ)
    (hν : ∀ k, BddDensity C R (ν k)) (hC : C ≠ ⊤) :
    Integrable (fun ξ => (∑' l : ℕ, wgt ((l + 1 : ℝ) * m) ξ) *
        ‖∑ k, charF (ν k) Real.log ξ‖ ^ 2) ∧
      ∫ ξ, (∑' l : ℕ, wgt ((l + 1 : ℝ) * m) ξ) * ‖∑ k, charF (ν k) Real.log ξ‖ ^ 2 =
        ∑' l : ℕ, Real.pi / ((l + 1) * m) * ∑ k, ∑ j,
          ∫ p, radialKernel ((l + 1) * m) p ∂((ν k).prod (ν j)) := by
  have := fun k => (hν k).isFiniteMeasure hC
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcpos : ∀ l : ℕ, (0 : ℝ) < (l + 1) * m := fun l => by positivity
  set F : ℕ → ℝ → ℝ := fun l ξ => wgt ((l + 1 : ℝ) * m) ξ * ‖∑ k, charF (ν k) Real.log ξ‖ ^ 2
  have hFq : ∀ l ξ, F l ξ = wgt ((l + 1 : ℝ) * m) ξ *
      qform (fun _ => (0 : ℝ)) (fun k => charF (ν k) Real.log ξ) ((l + 1 : ℝ) * m) := by
    intro l ξ; rw [qform_zero_angles]
  have hint : ∀ l, Integrable (F l) := fun l =>
    (integrable_wgt_qform _ ν (hcpos l) _).congr
      (Filter.Eventually.of_forall fun ξ => (hFq l ξ).symm)
  have hI : ∀ l, ∫ ξ, F l ξ = Real.pi / ((l + 1) * m) * ∑ k, ∑ j,
      ∫ p, radialKernel ((l + 1) * m) p ∂((ν k).prod (ν j)) := by
    intro l
    simp_rw [hFq]
    rw [integral_wgt_qform _ ν (hcpos l)]
    simp only [sub_self, mul_zero, Real.cos_zero, one_mul]
  have hsumm : Summable fun l => ∫ ξ, F l ξ := by
    simp_rw [hI]
    have hs : ∀ k j, HasSum (fun l : ℕ => (∫ p, radialKernel ((l + 1) * m) p ∂((ν k).prod (ν j))) /
        (l + 1)) _ := fun k j => (hν k).hasSum_integral_neg_log_one_sub_radialKernel (hν j) hC hm
    have := (hasSum_sum fun k (_ : k ∈ Finset.univ) =>
      hasSum_sum fun j (_ : j ∈ Finset.univ) => hs k j).summable.mul_left (Real.pi / m)
    refine this.congr fun l => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hH := integrable_tsum_of_nonneg (μ := volume) (f := F)
    (fun l ξ => mul_nonneg (wgt_nonneg _ _) (sq_nonneg _))
    (fun l => by
      have := fun k => continuous_charF (ν k) Real.measurable_log
      simp only [F, wgt]; fun_prop)
    hint hsumm (fun ξ => (summable_wgt_mul ξ hm).mul_right _)
  have e : (fun ξ => (∑' l : ℕ, wgt ((l + 1 : ℝ) * m) ξ) *
      ‖∑ k, charF (ν k) Real.log ξ‖ ^ 2) = fun ξ => ∑' l, F l ξ := by
    funext ξ; simp only [F, tsum_mul_right]
  rw [e]
  refine ⟨hH.1, ?_⟩
  rw [hH.2]
  simp_rw [hI]

open MeasureTheory Complex ENNReal

variable {C : ℝ≥0∞} {R : ℝ}

private theorem continuous_wgt {c : ℝ} (hc : 0 < c) : Continuous (wgt c) :=
  continuous_const.div (continuous_const.add (continuous_pow 2)) fun ξ =>
    (by positivity : (0 : ℝ) < c ^ 2 + ξ ^ 2).ne'

private theorem BddDensity.summable_self {ν : Measure ℝ} (h : BddDensity C R ν) (hC : C ≠ ⊤) :
    Summable fun n : ℕ => (∫ p, radialKernel ((n : ℝ) + 1) p ∂(ν.prod ν)) / ((n : ℝ) + 1) := by
  have := (h.hasSum_cos_mul_integral_radialKernel h hC 0 0).summable
  refine this.congr fun n => ?_
  simp only [sub_self, mul_zero, Real.cos_zero]
  ring

private theorem integral_wgt_norm_sq (ν : Measure ℝ) [IsFiniteMeasure ν] {c : ℝ} (hc : 0 < c) :
    ∫ ξ, wgt c ξ * ‖charF ν Real.log ξ‖ ^ 2 =
      Real.pi / c * ∫ p, radialKernel c p ∂(ν.prod ν) := by
  have := integral_wgt_re ν ν Real.measurable_log hc
  simp only [radialKernel]
  rw [← this]
  congr 1; funext ξ
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The tail of the truncation is controlled by the diagonal radial kernels. -/
private theorem integral_tail_le {m : ℕ} (ν : Fin m → Measure ℝ) (hν : ∀ k, BddDensity C R (ν k))
    (hC : C ≠ ⊤) (N : ℕ) :
    Integrable (fun ξ => (∑' n : ℕ, wgt (((n + N : ℕ) : ℝ) + 1) ξ) *
        (∑ k, ‖charF (ν k) Real.log ξ‖) ^ 2) ∧
      ∫ ξ, (∑' n : ℕ, wgt (((n + N : ℕ) : ℝ) + 1) ξ) * (∑ k, ‖charF (ν k) Real.log ξ‖) ^ 2 ≤
        m * Real.pi * ∑' n : ℕ, ∑ k,
          (∫ p, radialKernel (((n + N : ℕ) : ℝ) + 1) p ∂((ν k).prod (ν k))) /
            (((n + N : ℕ) : ℝ) + 1) := by
  have := fun k => (hν k).isFiniteMeasure hC
  have hcont := fun k => continuous_charF (ν k) Real.measurable_log
  set c : ℕ → ℝ := fun n => ((n + N : ℕ) : ℝ) + 1 with hcdef
  have hc : ∀ n, 0 < c n := fun n => by positivity
  set G : ℝ → ℝ := fun ξ => (∑ k, ‖charF (ν k) Real.log ξ‖) ^ 2
  set F : ℕ → ℝ → ℝ := fun n ξ => wgt (c n) ξ * G ξ
  have hGle : ∀ ξ, G ξ ≤ m * ∑ k, ‖charF (ν k) Real.log ξ‖ ^ 2 := by
    intro ξ
    have := @sq_sum_le_card_mul_sum_sq (Fin m) ℝ _ _ _ _ Finset.univ
      (fun k => ‖charF (ν k) Real.log ξ‖)
    simpa using this
  have hB : ∀ ξ, |G ξ| ≤ (∑ k, (ν k Set.univ).toReal) ^ 2 := by
    intro ξ
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.sum_le_sum fun k _ => norm_charF_le (ν k) Real.log ξ) 2
  have hGc : Continuous G := by simp only [G]; fun_prop
  have hint : ∀ n, Integrable (F n) := fun n =>
    integrable_wgt_mul (hc n) hGc.aestronglyMeasurable hB
  have hintk : ∀ n k, Integrable fun ξ => wgt (c n) ξ * ‖charF (ν k) Real.log ξ‖ ^ 2 := by
    intro n k
    refine integrable_wgt_mul (hc n) (by fun_prop) (B := (ν k Set.univ).toReal ^ 2) fun ξ => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_charF_le _ _ _) 2
  have hIle : ∀ n, ∫ ξ, F n ξ ≤ m * Real.pi * ∑ k,
      (∫ p, radialKernel (c n) p ∂((ν k).prod (ν k))) / c n := by
    intro n
    calc ∫ ξ, F n ξ ≤ ∫ ξ, (m : ℝ) * ∑ k, wgt (c n) ξ * ‖charF (ν k) Real.log ξ‖ ^ 2 := by
          refine integral_mono (hint n) ((integrable_finsetSum _ fun k _ => hintk n k).const_mul _)
            fun ξ => ?_
          simp only [F]
          rw [← Finset.mul_sum, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hGle ξ) (wgt_nonneg _ _)
      _ = _ := by
          rw [integral_const_mul, integral_finsetSum _ fun k _ => hintk n k]
          simp_rw [integral_wgt_norm_sq (ν _) (hc n)]
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  have hτ : Summable fun n => m * Real.pi * ∑ k,
      (∫ p, radialKernel (c n) p ∂((ν k).prod (ν k))) / c n := by
    refine Summable.mul_left _ (summable_sum fun k _ => ?_)
    exact (summable_nat_add_iff N).mpr ((hν k).summable_self hC)
  have hF0 : ∀ n ξ, 0 ≤ F n ξ := fun n ξ => mul_nonneg (wgt_nonneg _ _) (sq_nonneg _)
  have hsumm : Summable fun n => ∫ ξ, F n ξ :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (hF0 n)) hIle hτ
  have hH := integrable_tsum_of_nonneg (μ := volume) hF0
    (fun n => ((continuous_wgt (hc n)).mul hGc).measurable)
    hint hsumm (fun ξ => (summable_wgt_shift ξ N).mul_right _)
  have e : (fun ξ => (∑' n : ℕ, wgt (((n + N : ℕ) : ℝ) + 1) ξ) *
      (∑ k, ‖charF (ν k) Real.log ξ‖) ^ 2) = fun ξ => ∑' n, F n ξ := by
    funext ξ; simp only [F, G, c, tsum_mul_right]
  rw [e]
  refine ⟨hH.1, ?_⟩
  rw [hH.2, ← tsum_mul_left]
  exact Summable.tsum_le_tsum hIle hsumm hτ

open MeasureTheory Complex ENNReal Filter

variable {C : ℝ≥0∞} {R : ℝ}

private theorem ae_volume_ne_zero : ∀ᵐ ξ : ℝ, ξ ≠ 0 := by
  rw [ae_iff]; simp

/-- **Angular comparison.** Let `m ≥ 1` angles `θₖ` be pairwise incongruent modulo `2π`, let the
measures `νₖ` have density bounded by `C ≠ ∞` on `[0, R]`, and let
`S = ∑_{n ≥ 1} ∑_{k,l} cos (n (θₖ - θ_l)) / n · ∫ radialKernel n d(νₖ ⊗ ν_l)`. Then
`∑_{l ≥ 1} π / (l m) ∑_{k,j} ∫ radialKernel (l m) d(νₖ ⊗ νⱼ) ≤ π S`. -/
private theorem angular_ge {m : ℕ} (hm : 0 < m) (θ : Fin m → ℝ)
    (hθ : ∀ i j, i ≠ j → ∀ k : ℤ, θ i - θ j ≠ 2 * Real.pi * k) (ν : Fin m → Measure ℝ)
    (hν : ∀ k, BddDensity C R (ν k)) (hC : C ≠ ⊤) {S : ℝ}
    (hS : HasSum (fun n : ℕ => ∑ k, ∑ l, Real.cos ((n + 1) * (θ k - θ l)) / (n + 1) *
      ∫ p, radialKernel (n + 1) p ∂((ν k).prod (ν l))) S) :
    ∑' l : ℕ, Real.pi / ((l + 1) * m) * ∑ k, ∑ j,
        ∫ p, radialKernel ((l + 1) * m) p ∂((ν k).prod (ν j)) ≤ Real.pi * S := by
  have := fun k => (hν k).isFiniteMeasure hC
  obtain ⟨hXi, hX⟩ := integral_L_eq hm ν hν hC
  rw [← hX]
  set φ : ℝ → Fin m → ℂ := fun ξ k => charF (ν k) Real.log ξ
  set τ : ℕ → ℝ := fun n =>
    ∑ k, (∫ p, radialKernel ((n : ℝ) + 1) p ∂((ν k).prod (ν k))) / ((n : ℝ) + 1)
  have hN : ∀ N : ℕ, (∫ ξ, (∑' l : ℕ, wgt ((l + 1 : ℝ) * m) ξ) *
      ‖∑ k, charF (ν k) Real.log ξ‖ ^ 2) - m * Real.pi * ∑' n : ℕ, τ (n + N) ≤
      Real.pi * ∑ n ∈ Finset.range N, ∑ k, ∑ l, Real.cos ((n + 1) * (θ k - θ l)) / (n + 1) *
        ∫ p, radialKernel (n + 1) p ∂((ν k).prod (ν l)) := by
    intro N
    obtain ⟨hTi, hT⟩ := integral_tail_le ν hν hC N
    have hpart : Real.pi * ∑ n ∈ Finset.range N, ∑ k, ∑ l, Real.cos ((n + 1) * (θ k - θ l)) /
        (n + 1) * ∫ p, radialKernel (n + 1) p ∂((ν k).prod (ν l)) =
        ∫ ξ, ∑ n ∈ Finset.range N, wgt ((n : ℝ) + 1) ξ * qform θ (φ ξ) ((n : ℝ) + 1) := by
      rw [integral_finsetSum _ fun n _ => integrable_wgt_qform θ ν (by positivity) _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_wgt_qform θ ν (by positivity), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hpart]
    calc _ ≤ (∫ ξ, (∑' l : ℕ, wgt ((l + 1 : ℝ) * m) ξ) * ‖∑ k, charF (ν k) Real.log ξ‖ ^ 2) -
          ∫ ξ, (∑' n : ℕ, wgt (((n + N : ℕ) : ℝ) + 1) ξ) *
            (∑ k, ‖charF (ν k) Real.log ξ‖) ^ 2 := by linarith
      _ = ∫ ξ, ((∑' l : ℕ, wgt ((l + 1 : ℝ) * m) ξ) * ‖∑ k, charF (ν k) Real.log ξ‖ ^ 2 -
          (∑' n : ℕ, wgt (((n + N : ℕ) : ℝ) + 1) ξ) *
            (∑ k, ‖charF (ν k) Real.log ξ‖) ^ 2) := (integral_sub hXi hTi).symm
      _ ≤ _ := by
          refine integral_mono_ae (hXi.sub hTi)
            (integrable_finsetSum _ fun n _ => integrable_wgt_qform θ ν (by positivity) _) ?_
          filter_upwards [ae_volume_ne_zero] with ξ hξ
          exact trunc_circle_ge m hm θ hθ (φ ξ) hξ N
  have hτ : Summable τ := summable_sum fun k _ => (hν k).summable_self hC
  have hlim : Tendsto (fun N : ℕ => Real.pi * ∑ n ∈ Finset.range N, ∑ k, ∑ l,
      Real.cos ((n + 1) * (θ k - θ l)) / (n + 1) * ∫ p, radialKernel (n + 1) p ∂((ν k).prod (ν l)) +
      m * Real.pi * ∑' n : ℕ, τ (n + N)) atTop (nhds (Real.pi * S + m * Real.pi * 0)) :=
    (hS.tendsto_sum_nat.const_mul _).add ((tendsto_sum_nat_add τ).const_mul _)
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun N => ?_
  linarith [hN N]

end MathlibExt.NumberTheory.SchinzelZassenhaus.HedgehogEnergy

/-! ### Energy of radial measures on `m` rays

Assembly of the angular comparison and the symmetric radial bound: a finite measure on `m` rays
at distinct angles, whose radial parts are dominated by Lebesgue measure on `[0, R]`, has
logarithmic energy at least `(mass)² (log 4 / m - log R)`.
-/

namespace MathlibExt.NumberTheory.SchinzelZassenhaus.HedgehogEnergy


open MeasureTheory

private theorem prod_finset_sum_univ {α : Type*} [MeasurableSpace α] {m : ℕ} (μ : Fin m → Measure α)
    [∀ k, SFinite (μ k)] :
    (∑ k, μ k).prod (∑ l, μ l) = ∑ k, ∑ l, (μ k).prod (μ l) := by
  rw [← Measure.sum_fintype, Measure.prod_sum, Measure.sum_fintype, Fintype.sum_prod_type]

private theorem integral_prod_finset_sum {α : Type*} [MeasurableSpace α] {m : ℕ}
    (μ : Fin m → Measure α) [∀ k, SFinite (μ k)] {f : α × α → ℝ}
    (hf : ∀ k l, Integrable f ((μ k).prod (μ l))) :
    Integrable f ((∑ k, μ k).prod (∑ l, μ l)) ∧
      ∫ p, f p ∂((∑ k, μ k).prod (∑ l, μ l)) = ∑ k, ∑ l, ∫ p, f p ∂((μ k).prod (μ l)) := by
  rw [prod_finset_sum_univ]
  have hi : ∀ k ∈ Finset.univ, Integrable f (∑ l, (μ k).prod (μ l)) := fun k _ =>
    integrable_finsetSum_measure.mpr fun l _ => hf k l
  refine ⟨integrable_finsetSum_measure.mpr hi, ?_⟩
  rw [integral_finsetSum_measure hi]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum_measure fun l _ => hf k l]

open MeasureTheory Complex ENNReal

/-- The ray map `t ↦ t e^{iθ}`. -/
private noncomputable def ray (θ t : ℝ) : ℂ := (t : ℂ) * exp (θ * I)

private theorem continuous_ray (θ : ℝ) : Continuous (ray θ) := by unfold ray; fun_prop

private theorem norm_ray (θ t : ℝ) : ‖ray θ t‖ = |t| := by
  rw [ray, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

variable {C : ℝ≥0∞} {R : ℝ}

private theorem BddDensity.integrable_log_norm_ray {ν ν' : Measure ℝ} (h : BddDensity C R ν)
    (h' : BddDensity C R ν') (hC : C ≠ ⊤) (a b : ℝ) :
    Integrable (fun p : ℝ × ℝ => Real.log ‖ray a p.1 - ray b p.2‖) (ν.prod ν') := by
  have := h.isFiniteMeasure hC
  have := h'.isFiniteMeasure hC
  refine ((h.integrable_log_abs_sub h' hC).abs.add (integrable_const |Real.log (2 * R)|)).mono'
    ((((continuous_ray a).comp continuous_fst).sub ((continuous_ray b).comp
      continuous_snd)).norm.measurable.log.aestronglyMeasurable) ?_
  filter_upwards [h.ae_prod_mem_Ioc_and_ne h'] with p hp
  have hx := hp.1; have hy := hp.2.1
  have hlow : |p.1 - p.2| ≤ ‖ray a p.1 - ray b p.2‖ := by
    have := abs_norm_sub_norm_le (ray a p.1) (ray b p.2)
    rwa [norm_ray, norm_ray, abs_of_pos hx.1, abs_of_pos hy.1] at this
  have hup : ‖ray a p.1 - ray b p.2‖ ≤ 2 * R := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_ray, norm_ray, abs_of_pos hx.1, abs_of_pos hy.1]
    linarith [hx.2, hy.2]
  have hpos : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hp.2.2)
  have h1 := Real.log_le_log hpos hlow
  have h2 := Real.log_le_log (hpos.trans_le hlow) hup
  rw [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log |p.1 - p.2|), abs_nonneg (Real.log (2 * R))]
  · linarith [le_abs_self (Real.log (2 * R)), abs_nonneg (Real.log |p.1 - p.2|)]

open MeasureTheory Complex ENNReal

variable {C : ℝ≥0∞} {R : ℝ}

private theorem bddDensity_sum {m : ℕ} (ν : Fin m → Measure ℝ) (hν : ∀ k, BddDensity C R (ν k)) :
    BddDensity (m * C) R (∑ k, ν k) := by
  intro s
  rw [FunLike.coe_sum, Finset.sum_apply]
  calc ∑ k, ν k s ≤ ∑ _k : Fin m, (C • volume.restrict (Set.Icc 0 R)) s :=
        Finset.sum_le_sum fun k _ => hν k s
    _ = ((m * C) • volume.restrict (Set.Icc 0 R)) s := by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Energy bound on `m` rays.** Let `ν_k` be finite measures on `[0, R]` dominated by a
multiple of Lebesgue measure, carried to the rays `t ↦ t e^{i θ_k}` at `m` distinct angles. The
resulting measure has integrable logarithmic kernel and energy at least
`(mass)² (log 4 / m - log R)`. -/
private theorem ray_energy_ge {m : ℕ} (hm : 0 < m) (θ : Fin m → ℝ)
    (hθ : ∀ i j, i ≠ j → ∀ k : ℤ, θ i - θ j ≠ 2 * Real.pi * k) (hR : 0 < R)
    (ν : Fin m → Measure ℝ) (hν : ∀ k, BddDensity C R (ν k)) (hC : C ≠ ⊤) :
    Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
        ((∑ k, (ν k).map (ray (θ k))).prod (∑ k, (ν k).map (ray (θ k)))) ∧
      ((∑ k, (ν k).map (ray (θ k))) Set.univ).toReal ^ 2 * (Real.log 4 / m - Real.log R) ≤
        ∫ p, -Real.log ‖p.1 - p.2‖ ∂((∑ k, (ν k).map (ray (θ k))).prod
          (∑ k, (ν k).map (ray (θ k)))) := by
  have := fun k => (hν k).isFiniteMeasure hC
  have hmeas : ∀ k, Measurable (ray (θ k)) := fun k => (continuous_ray _).measurable
  have hfm : Measurable fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖ :=
    (measurable_fst.sub measurable_snd).norm.log
  -- transfer to the radial measures
  have hmap : ∀ k l, ((ν k).map (ray (θ k))).prod ((ν l).map (ray (θ l))) =
      ((ν k).prod (ν l)).map (Prod.map (ray (θ k)) (ray (θ l))) := fun k l =>
    Measure.map_prod_map _ _ (hmeas k) (hmeas l)
  have hpm : ∀ k l, Measurable (Prod.map (ray (θ k)) (ray (θ l))) := fun k l =>
    (hmeas k).prodMap (hmeas l)
  have hint : ∀ k l, Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
      (((ν k).map (ray (θ k))).prod ((ν l).map (ray (θ l)))) := by
    intro k l
    rw [hmap, integrable_map_measure hfm.aestronglyMeasurable (hpm k l).aemeasurable]
    exact (hν k).integrable_log_norm_ray (hν l) hC (θ k) (θ l)
  have hdec := integral_prod_finset_sum (fun k => (ν k).map (ray (θ k))) hint
  have hdecN := integral_prod_finset_sum (fun k => (ν k).map (ray (θ k)))
    (f := fun p : ℂ × ℂ => -Real.log ‖p.1 - p.2‖) fun k l => (hint k l).neg
  refine ⟨hdec.1, ?_⟩
  rw [hdecN.2]
  have hpair : ∀ k l, ∫ p, -Real.log ‖p.1 - p.2‖ ∂(((ν k).map (ray (θ k))).prod
      ((ν l).map (ray (θ l)))) =
      (∫ p, (-Real.log ‖(p.1 : ℂ) * exp (θ k * I) - (p.2 : ℂ) * exp (θ l * I)‖ +
        Real.log (max p.1 p.2)) ∂((ν k).prod (ν l))) +
      ∫ p, -Real.log (max p.1 p.2) ∂((ν k).prod (ν l)) := by
    intro k l
    rw [hmap, integral_map (f := fun p : ℂ × ℂ => -Real.log ‖p.1 - p.2‖) (hpm k l).aemeasurable
      hfm.neg.aestronglyMeasurable]
    have hA : Integrable (fun p : ℝ × ℝ => -Real.log ‖(p.1 : ℂ) * exp (θ k * I) -
        (p.2 : ℂ) * exp (θ l * I)‖ + Real.log (max p.1 p.2)) ((ν k).prod (ν l)) :=
      ((hν k).integrable_log_norm_ray (hν l) hC (θ k) (θ l)).neg.add
        ((hν k).integrable_log_max (hν l) hC)
    have hB : Integrable (fun p : ℝ × ℝ => -Real.log (max p.1 p.2)) ((ν k).prod (ν l)) :=
      ((hν k).integrable_log_max (hν l) hC).neg
    rw [← integral_add hA hB]
    congr 1; funext p
    simp only [Prod.map, ray]
    ring
  simp_rw [hpair, Finset.sum_add_distrib]
  set S := ∑ k, ∑ l, ∫ p, (-Real.log ‖(p.1 : ℂ) * exp (θ k * I) - (p.2 : ℂ) * exp (θ l * I)‖ +
    Real.log (max p.1 p.2)) ∂((ν k).prod (ν l))
  have hS : HasSum (fun n : ℕ => ∑ k, ∑ l, Real.cos ((n + 1) * (θ k - θ l)) / (n + 1) *
      ∫ p, radialKernel (n + 1) p ∂((ν k).prod (ν l))) S :=
    hasSum_sum fun k _ => hasSum_sum fun l _ => (hν k).hasSum_cos_mul_integral_radialKernel
    (hν l) hC (θ k) (θ l)
  have hang := angular_ge hm θ hθ ν hν hC hS
  set νs := ∑ k, ν k
  have hνs : BddDensity (m * C) R νs := bddDensity_sum ν hν
  have hC' : (m : ℝ≥0∞) * C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hC
  have hrad := hνs.symmetrized_energy_ge hC' hR hm
  have hmax := integral_prod_finset_sum ν (f := fun p : ℝ × ℝ => -Real.log (max p.1 p.2))
    fun k l => ((hν k).integrable_log_max (hν l) hC).neg
  have hker : ∀ c : ℝ, 0 ≤ c → ∫ p, radialKernel c p ∂(νs.prod νs) =
      ∑ k, ∑ l, ∫ p, radialKernel c p ∂((ν k).prod (ν l)) := fun c hc =>
    (integral_prod_finset_sum ν (f := radialKernel c) fun k l =>
      (integrable_const (1 : ℝ)).mono' (measurable_radialKernel c).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          have hnn : 0 ≤ radialKernel c p := Real.exp_nonneg _
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          exact radialKernel_le_one hc p)).2
  have hmass : (∑ k, (ν k).map (ray (θ k))) Set.univ = νs Set.univ := by
    simp only [νs, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Measure.map_apply (hmeas k) MeasurableSet.univ, Set.preimage_univ]
  rw [hmass]
  have htsum : ∑' l : ℕ, (∫ p, radialKernel ((l + 1) * m) p ∂(νs.prod νs)) / ((l + 1) * m) ≤ S := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have : ∑' l : ℕ, (∫ p, radialKernel ((l + 1) * m) p ∂(νs.prod νs)) / ((l + 1) * m) =
        (∑' l : ℕ, Real.pi / ((l + 1) * m) * ∑ k, ∑ j,
          ∫ p, radialKernel ((l + 1) * m) p ∂((ν k).prod (ν j))) / Real.pi := by
      rw [← tsum_div_const]
      congr 1; funext l
      rw [hker _ (by positivity)]
      field_simp
    rw [this, div_le_iff₀ hpi]
    linarith
  rw [← hmax.2] at *
  linarith

end MathlibExt.NumberTheory.SchinzelZassenhaus.HedgehogEnergy

namespace MathlibExt.NumberTheory.SchinzelZassenhaus.HedgehogEnergy

open MeasureTheory ENNReal Complex

private theorem map_finset_sum_smul {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (t : Finset ι) (a : ι → ℝ≥0∞) (μ : ι → Measure α) :
    (∑ i ∈ t, a i • μ i).map f = ∑ i ∈ t, a i • (μ i).map f := by
  simp only [← Measure.mapₗ_apply_of_measurable hf, map_sum, map_smul]

private theorem arg_sub_ne_two_pi_mul {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hzw : z ≠ w)
    (k : ℤ) : z.arg - w.arg ≠ 2 * Real.pi * k := by
  intro h
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  have h3 := Complex.neg_pi_lt_arg w
  have h4 := Complex.arg_le_pi w
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    have hlt : 2 * Real.pi * (k : ℝ) < 2 * Real.pi := by linarith
    have hgt : -(2 * Real.pi) < 2 * Real.pi * (k : ℝ) := by linarith
    have a : (k : ℝ) < 1 := by nlinarith
    have b : -1 < (k : ℝ) := by nlinarith
    have : k < 1 := by exact_mod_cast a
    have : -1 < k := by exact_mod_cast b
    omega
  subst hk0
  apply hzw
  rw [← (by simpa [hz] using Complex.norm_mul_exp_arg_mul_I z : exp (z.arg * I) = z),
    ← (by simpa [hw] using Complex.norm_mul_exp_arg_mul_I w : exp (w.arg * I) = w)]
  congr 2
  push_cast at h
  exact_mod_cast (sub_eq_zero.mp (by simpa using h))

end MathlibExt.NumberTheory.SchinzelZassenhaus.HedgehogEnergy

namespace MathlibExt.NumberTheory.SchinzelZassenhaus

open MeasureTheory ENNReal Complex HedgehogEnergy

/-- The measure $\sum_{i \in s} c_i \cdot (t \mapsto t u_i)_* \lambda_{[r_i, r_i + h_i]}$ on
$\mathbb{C}$, where $\lambda_{[a, b]}$ is Lebesgue measure on $[a, b]$, with each weight $c_i$ read
through `ENNReal.ofReal` (so a negative weight counts as $0$). -/
noncomputable def raySegmentsMeasure {ι : Type*} (s : Finset ι) (u : ι → ℂ) (r h c : ι → ℝ) :
    Measure ℂ :=
  ∑ i ∈ s, ENNReal.ofReal (c i) •
    (volume.restrict (Set.Icc (r i) (r i + h i))).map (fun t : ℝ => (t : ℂ) * u i)

private theorem measurable_mul_const_ofReal (z : ℂ) : Measurable fun t : ℝ => (t : ℂ) * z := by
  fun_prop

/-- If $h_i \ge 0$ and $c_i \ge 0$ for all $i \in s$, the total mass of
`raySegmentsMeasure s u r h c` is $\sum_{i \in s} c_i h_i$. -/
theorem raySegmentsMeasure_univ {ι : Type*} (s : Finset ι) (u : ι → ℂ) (r h c : ι → ℝ)
    (hh : ∀ i ∈ s, 0 ≤ h i) (hc : ∀ i ∈ s, 0 ≤ c i) :
    (raySegmentsMeasure s u r h c) Set.univ = ENNReal.ofReal (∑ i ∈ s, c i * h i) := by
  rw [raySegmentsMeasure, FunLike.coe_sum, Finset.sum_apply,
    ENNReal.ofReal_sum_of_nonneg fun i hi => mul_nonneg (hc i hi) (hh i hi)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, Measure.map_apply (measurable_mul_const_ofReal _)
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc, smul_eq_mul, ENNReal.ofReal_mul (hc i hi)]
  ring_nf

open MeasureTheory ENNReal Complex HedgehogEnergy

/-- **Dubinin's theorem, energy form**, for smeared point configurations. Let $\mu$ be the measure
`raySegmentsMeasure s u r h c`, where for every $i \in s$ the direction $u_i$ has
$\lVert u_i \rVert = 1$, $0 \le r_i$, $0 \le h_i$, $r_i + h_i \le R$ and $c_i \ge 0$, and the
directions $u_i$, $i \in s$, take at most $m$ distinct values. Then
$(z, w) \mapsto \log \lVert z - w \rVert$ is $(\mu \otimes \mu)$-integrable and
$\mu(\mathbb{C})^2 (\log 4 / m - \log R) \le \iint -\log \lVert z - w \rVert \, d\mu(z) \, d\mu(w)$.

Source: V. Dimitrov, *A proof of the Schinzel–Zassenhaus conjecture on polynomials*,
arXiv:1912.12545v1, Section 3, Theorem 3 (Dubinin's bound for the transfinite diameter of a
hedgehog); the source does not state this energy form. -/
theorem hedgehog_energy_ge {ι : Type*} (s : Finset ι) (u : ι → ℂ) (hu : ∀ i ∈ s, ‖u i‖ = 1)
    (m : ℕ) (hm : (s.image u).card ≤ m) (R : ℝ) (r h c : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hh : ∀ i ∈ s, 0 ≤ h i) (hrR : ∀ i ∈ s, r i + h i ≤ R)
    (hc : ∀ i ∈ s, 0 ≤ c i) :
    Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
        ((raySegmentsMeasure s u r h c).prod (raySegmentsMeasure s u r h c)) ∧
      ((raySegmentsMeasure s u r h c) Set.univ).toReal ^ 2 * (Real.log 4 / m - Real.log R) ≤
        ∫ p, -Real.log ‖p.1 - p.2‖ ∂((raySegmentsMeasure s u r h c).prod
          (raySegmentsMeasure s u r h c)) := by
  classical
  set μ := raySegmentsMeasure s u r h c with hμdef
  by_cases hμ0 : μ = 0
  · rw [hμ0, Measure.zero_prod]
    simp
  have hmass : μ Set.univ = ENNReal.ofReal (∑ i ∈ s, c i * h i) :=
    raySegmentsMeasure_univ s u r h c hh hc
  obtain ⟨i₀, hi₀, hpos⟩ : ∃ i ∈ s, 0 < c i * h i := by
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    apply hμ0
    rw [← Measure.measure_univ_eq_zero, hmass, ENNReal.ofReal_eq_zero]
    exact Finset.sum_nonpos hcon
  have hR : 0 < R := by
    have : 0 < h i₀ := pos_of_mul_pos_right hpos (hc i₀ hi₀)
    linarith [hr i₀ hi₀, hrR i₀ hi₀]
  set D := s.image u with hD
  set m' := D.card
  have hm' : 0 < m' := Finset.card_pos.mpr ⟨u i₀, Finset.mem_image_of_mem u hi₀⟩
  let e := D.equivFin
  let d : Fin m' → ℂ := fun k => (e.symm k : ℂ)
  have hdD : ∀ k, d k ∈ D := fun k => (e.symm k).2
  have hd1 : ∀ k, ‖d k‖ = 1 := by
    intro k
    obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp (hdD k)
    rw [← hie]; exact hu i hi
  have hdinj : Function.Injective d := fun k l hkl => e.symm.injective (Subtype.ext hkl)
  let θ : Fin m' → ℝ := fun k => (d k).arg
  have hθ : ∀ i j, i ≠ j → ∀ k : ℤ, θ i - θ j ≠ 2 * Real.pi * k := fun i j hij k =>
    arg_sub_ne_two_pi_mul (hd1 i) (hd1 j) (hdinj.ne hij) k
  let ν : Fin m' → Measure ℝ := fun k => ∑ i ∈ s with u i = d k,
    ENNReal.ofReal (c i) • volume.restrict (Set.Icc (r i) (r i + h i))
  set C : ℝ≥0∞ := ∑ i ∈ s, ENNReal.ofReal (c i)
  have hC : C ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => ENNReal.ofReal_ne_top
  have hν : ∀ k, BddDensity C R (ν k) := by
    intro k t
    simp only [ν, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    calc ∑ i ∈ s with u i = d k, ENNReal.ofReal (c i) *
          volume.restrict (Set.Icc (r i) (r i + h i)) t
        ≤ ∑ i ∈ s with u i = d k, ENNReal.ofReal (c i) * volume.restrict (Set.Icc 0 R) t := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := (Finset.mem_filter.mp hi).1
          exact mul_le_mul_right
            (Measure.restrict_mono (Set.Icc_subset_Icc (hr i hi') (hrR i hi')) le_rfl t) _
      _ ≤ ∑ i ∈ s, ENNReal.ofReal (c i) * volume.restrict (Set.Icc 0 R) t :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = C * volume.restrict (Set.Icc 0 R) t := by rw [Finset.sum_mul]
  have hray : ∀ k, ray (θ k) = fun t : ℝ => (t : ℂ) * d k := by
    intro k; funext t
    have hk : exp ((d k).arg * I) = d k := by
      simpa [hd1 k] using Complex.norm_mul_exp_arg_mul_I (d k)
    simp only [ray, θ, hk]
  have hμeq : μ = ∑ k, (ν k).map (ray (θ k)) := by
    simp_rw [hray]
    simp only [ν]
    simp_rw [map_finset_sum_smul (measurable_mul_const_ofReal _)]
    have hfib : ∀ k, (∑ i ∈ s with u i = d k, ENNReal.ofReal (c i) •
        (volume.restrict (Set.Icc (r i) (r i + h i))).map (fun t : ℝ => (t : ℂ) * d k)) =
        ∑ i ∈ s with u i = d k, ENNReal.ofReal (c i) •
        (volume.restrict (Set.Icc (r i) (r i + h i))).map (fun t : ℝ => (t : ℂ) * u i) := by
      intro k
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    simp_rw [hfib]
    let G : ℂ → Measure ℂ := fun y => ∑ i ∈ s with u i = y, ENNReal.ofReal (c i) •
        (volume.restrict (Set.Icc (r i) (r i + h i))).map (fun t : ℝ => (t : ℂ) * u i)
    change μ = ∑ k, G (d k)
    rw [show (∑ k, G (d k)) = ∑ y : D, G y from Equiv.sum_comp e.symm (fun y : D => G y),
      Finset.sum_coe_sort D G, hD,
      Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem u hi)]
    rfl
  obtain ⟨hI, hE⟩ := ray_energy_ge hm' θ hθ hR ν hν hC
  rw [hμeq]
  refine ⟨hI, le_trans ?_ hE⟩
  gcongr

end MathlibExt.NumberTheory.SchinzelZassenhaus
