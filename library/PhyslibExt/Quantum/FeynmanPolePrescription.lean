/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Feynman pole prescription in one energy variable

Evaluate the scalar energy integral and determine where the damped kernels converge uniformly.

## i. Overview

For a pole below the real axis, the exponentially damped function of absolute time
has an elementary Fourier transform. Splitting that integral at zero and applying
Fourier inversion gives the scalar kernel for every time, including zero.

Joint continuity on compact rectangles gives uniform convergence on bounded time sets.
On the whole line each damped kernel vanishes at infinity, whereas the limiting kernel
has constant positive modulus.

## ii. Key results

- `WantedExt.Physics.feynman_polePrescription` evaluates the scalar energy integral,
  locates the poles, and describes the convergence as the damping tends to zero.

## iii. Table of contents

- A. Absolute integrability
- B. Fourier inversion
- C. Uniform convergence on bounded sets
- D. The pole prescription

## iv. References

- R. P. Feynman, [*The Theory of Positrons*](https://doi.org/10.1103/PhysRev.76.749),
  equation (17) and section 6, equations (31)–(33). The energy contour in the discussion
  following (33) motivates the pole signs. The finite-damping identity and convergence
  statements in this scalar formulation are derived here.
-/

open MeasureTheory Filter Topology Set FourierTransform Complex
open scoped Real

namespace WantedExt.Physics

/-! ## A. Absolute integrability -/

-- Each factor of the denominator is at least the distance of its pole from the real axis.
private lemma quadratic_bound {z : ℂ} (hz : z.im < 0) (p : ℝ) :
    0 < ‖(p : ℂ) ^ 2 - z ^ 2‖ ∧
    ‖((p : ℂ) ^ 2 - z ^ 2)⁻¹‖ ≤
      (1 + (1 + ‖z‖ ^ 2) / z.im ^ 2) * (1 + p ^ 2)⁻¹ := by
  have hlow : z.im ^ 2 ≤ ‖(p : ℂ) ^ 2 - z ^ 2‖ := by
    rw [sq_sub_sq, norm_mul, ← sq_abs, sq]
    exact mul_le_mul (by simpa using abs_im_le_norm ((p : ℂ) + z))
      (by simpa using abs_im_le_norm ((p : ℂ) - z)) (abs_nonneg _) (norm_nonneg _)
  have hi := lt_of_lt_of_le (sq_pos_of_ne_zero hz.ne) hlow
  refine ⟨hi, ?_⟩
  have ht : p ^ 2 ≤ ‖(p : ℂ) ^ 2 - z ^ 2‖ + ‖z‖ ^ 2 := by
    calc
      _ = ‖(p : ℂ) ^ 2‖ := by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ ‖(p : ℂ) ^ 2 - z ^ 2‖ + ‖z ^ 2‖ := norm_le_norm_sub_add _ _
      _ = _ := by rw [norm_pow]
  have ha : 1 + ‖z‖ ^ 2 ≤ (1 + ‖z‖ ^ 2) / z.im ^ 2 * ‖(p : ℂ) ^ 2 - z ^ 2‖ := by
    conv_lhs => rw [← div_mul_cancel₀ (1 + ‖z‖ ^ 2) (sq_pos_of_ne_zero hz.ne).ne']
    exact mul_le_mul_of_nonneg_left hlow (by positivity)
  rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + p ^ 2),
    inv_mul_le_iff₀ hi, mul_add, mul_one, mul_comm ‖_‖]
  linarith

private lemma propagator_integrable {z : ℂ} (hz : z.im < 0) (t : ℝ) :
    Integrable (fun p : ℝ => exp (-I * (p : ℂ) * (t : ℂ)) / ((p : ℂ) ^ 2 - z ^ 2)) := by
  have hne : ∀ p : ℝ, (p : ℂ) ^ 2 - z ^ 2 ≠ 0 :=
    fun p => norm_pos_iff.mp (quadratic_bound hz p).1
  have hc : Continuous (fun p : ℝ => exp (-I * (p : ℂ) * (t : ℂ)) /
      ((p : ℂ) ^ 2 - z ^ 2)) := by fun_prop (disch := exact hne _)
  refine (integrable_inv_one_add_sq.const_mul (1 + (1 + ‖z‖ ^ 2) / z.im ^ 2)).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have he : ‖exp (-I * (p : ℂ) * (t : ℂ))‖ = 1 := by simp [Complex.norm_exp]
  simpa only [norm_div, he, one_div, norm_inv] using (quadratic_bound hz p).2

/-! ## B. Fourier inversion -/

/-- The damped exponential in the time coordinate used for Mathlib's Fourier transform. -/
private noncomputable def polePulse (z : ℂ) (x : ℝ) : ℂ :=
  exp (-2 * (π : ℂ) * I * z * (|x| : ℝ))

private lemma pulse_integral {z : ℂ} (hz : z.im < 0) (p : ℝ) :
    let f := fun x : ℝ => exp (↑(-2 * π * x * p) * I) * polePulse z x
    Integrable f ∧ (∫ x, f x) = I * z / (π : ℂ) * ((p : ℂ) ^ 2 - z ^ 2)⁻¹ := by
  intro f
  let a : ℂ := 2 * (π : ℂ) * I * (z - p)
  let b : ℂ := -2 * (π : ℂ) * I * (z + p)
  have ha : 0 < a.re := by
    simp [a, Complex.mul_re, Complex.mul_im]
    nlinarith [mul_neg_of_pos_of_neg Real.pi_pos hz]
  have hb : b.re < 0 := by
    simp [b, Complex.mul_re, Complex.mul_im]
    nlinarith [mul_neg_of_pos_of_neg Real.pi_pos hz]
  have hl : EqOn f (fun x : ℝ => exp (a * x)) (Iic 0) := by
    intro x hx
    dsimp [f, polePulse, a]
    rw [abs_of_nonpos hx, ← Complex.exp_add]
    push_cast
    ring_nf
  have hr : EqOn f (fun x : ℝ => exp (b * x)) (Ioi 0) := by
    intro x hx
    dsimp [f, polePulse, b]
    rw [abs_of_pos hx, ← Complex.exp_add]
    push_cast
    ring_nf
  have hL := (integrableOn_congr_fun hl measurableSet_Iic).mpr
    (integrableOn_exp_mul_complex_Iic ha 0)
  have hR := (integrableOn_congr_fun hr measurableSet_Ioi).mpr
    (integrableOn_exp_mul_complex_Ioi hb 0)
  have hf : Integrable f := by simpa using hL.union hR
  refine ⟨hf, ?_⟩
  rw [← integral_add_compl measurableSet_Iic hf, compl_Iic,
    setIntegral_congr_fun measurableSet_Iic hl, setIntegral_congr_fun measurableSet_Ioi hr,
    integral_exp_mul_complex_Iic ha, integral_exp_mul_complex_Ioi hb]
  have ha' : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hb' : b ≠ 0 := by
    intro h
    simp [h] at hb
  have hd := norm_pos_iff.mp (quadratic_bound hz p).1
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [ofReal_zero, mul_zero, mul_zero, Complex.exp_zero]
  field_simp
  dsimp [a, b]
  ring_nf
  simp

private lemma pole_integral {z : ℂ} (hz : z.im < 0) (t : ℝ) :
    (1 / (2 * (π : ℂ))) * (∫ p : ℝ, exp (-I * (p : ℂ) * (t : ℂ)) /
      ((p : ℂ) ^ 2 - z ^ 2)) = -I / (2 * z) * exp (-I * z * ((|t| : ℝ) : ℂ)) := by
  have hf : Integrable (polePulse z) := by
    simpa using (pulse_integral hz 0).1
  have hc : Continuous (polePulse z) := by
    unfold polePulse
    fun_prop
  have ht : 𝓕 (polePulse z) = fun p : ℝ =>
      I * z / (π : ℂ) * ((p : ℂ) ^ 2 - z ^ 2)⁻¹ := by
    funext p
    rw [Real.fourier_real_eq_integral_exp_smul]
    exact (pulse_integral hz p).2
  have hg : Integrable (𝓕 (polePulse z)) := by
    rw [ht]
    simpa using (propagator_integrable hz 0).const_mul (I * z / (π : ℂ))
  have h := hf.fourierInv_fourier_eq hg (hc.continuousAt (x := -(t / (2 * π))))
  rw [Real.fourierInv_eq_fourier_neg, neg_neg, Real.fourier_real_eq_integral_exp_smul, ht] at h
  have hw (p : ℝ) :
      exp (↑(-2 * π * p * (t / (2 * π))) * I) •
        (I * z / (π : ℂ) * ((p : ℂ) ^ 2 - z ^ 2)⁻¹) =
      I * z / (π : ℂ) * (exp (-I * (p : ℂ) * (t : ℂ)) / ((p : ℂ) ^ 2 - z ^ 2)) := by
    have hphase : -2 * π * p * (t / (2 * π)) = -(p * t) := by
      field_simp
    rw [hphase, ofReal_neg, ofReal_mul, show -((p : ℂ) * t) * I = -I * p * t by ring]
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  simp_rw [hw] at h
  rw [integral_const_mul, polePulse, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * π)] at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz' : z ≠ 0 := by
    intro he
    simp [he] at hz
  have htime : -2 * (π : ℂ) * I * z * ↑(|t| / (2 * π)) = -I * z * ↑|t| := by
    push_cast
    field_simp
  rw [htime] at h
  rw [← h]
  generalize (∫ p : ℝ, exp (-I * (p : ℂ) * (t : ℂ)) / ((p : ℂ) ^ 2 - z ^ 2)) = c
  field_simp
  ring_nf
  simp

/-! ## C. Uniform convergence on bounded sets -/

/-- The closed form of the scalar kernel with energy `E` and damping parameter `δ`. -/
private noncomputable def poleKernel (E δ t : ℝ) : ℂ :=
  -I / (2 * ((E : ℂ) - I * δ)) * exp (-I * ((E : ℂ) - I * δ) * ↑|t|)

private lemma pole_uniform_on {E : ℝ} (hE : 0 < E) {s : Set ℝ} (hs : Bornology.IsBounded s) :
    TendstoUniformlyOn (poleKernel E) (poleKernel E 0) (𝓝[>] 0) s := by
  have hne (δ : ℝ) : (E : ℂ) - I * δ ≠ 0 := by
    intro h
    exact hE.ne' (by simpa using congrArg Complex.re h)
  have hc : Continuous (fun x : ℝ × ℝ => poleKernel E x.1 x.2) := by
    unfold poleKernel
    fun_prop (disch := exact fun x => mul_ne_zero two_ne_zero (hne x.1))
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hs.isCompact_closure
  have hu := hK.uniformContinuousOn_of_continuous hc.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨d, hd, hu'⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hd)] with δ hδ
  intro t ht
  have htc : t ∈ closure s := subset_closure ht
  refine hu' (0, t) ⟨⟨le_rfl, zero_le_one⟩, htc⟩
    (δ, t) ⟨⟨hδ.1.le, (lt_min_iff.mp hδ.2).1.le⟩, htc⟩ ?_
  simpa [Prod.dist_eq, Real.dist_eq, abs_of_pos hδ.1, hd] using (lt_min_iff.mp hδ.2).2

private lemma pole_not_uniform {E : ℝ} (hE : 0 < E) :
    ¬ TendstoUniformly (poleKernel E) (poleKernel E 0) (𝓝[>] 0) := by
  let c := ‖-I / (2 * (E : ℂ))‖
  have hc : 0 < c := norm_pos_iff.mpr
    (div_ne_zero (neg_ne_zero.mpr I_ne_zero) (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hE.ne')))
  have hc0 (t : ℝ) : ‖poleKernel E 0 t‖ = c := by
    simp [poleKernel, Complex.norm_exp, c]
  intro h
  have hu := Metric.tendstoUniformly_iff.mp h (c / 2) (half_pos hc)
  obtain ⟨δ, hδ, hclose⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and hu).exists
  change 0 < δ at hδ
  have hlim : Tendsto (fun t : ℝ => ‖poleKernel E δ t‖) atTop (𝓝 0) := by
    have ha : Tendsto (fun t : ℝ => |t|) atTop atTop :=
      tendsto_id.congr' (by filter_upwards [eventually_ge_atTop 0] with t ht using
        (abs_of_nonneg ht).symm)
    have hb := Real.tendsto_exp_atBot.comp (ha.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
    have hw := hb.const_mul ‖-I / (2 * ((E : ℂ) - I * δ))‖
    simpa [Function.comp_def, poleKernel, norm_mul, Complex.norm_exp] using hw
  obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds (half_pos hc))).exists
  have hdist := hclose t
  rw [dist_eq_norm] at hdist
  linarith [norm_sub_norm_le (poleKernel E 0 t) (poleKernel E δ t), hc0 t]

/-! ## D. The pole prescription -/

/-- **Feynman's pole prescription for the scalar energy integral.**
Let $E>0$ and $0<\delta<E$ be real, and put $E_\delta=E-i\delta$.
For every real time $t$, the function $p\mapsto e^{-ipt}/(p^2-E_\delta^2)$ is Lebesgue integrable
on the real line. Its integral divided by $2\pi$ is $K_\delta(t)=-i e^{-iE_\delta|t|}/(2E_\delta)$.
As $\delta\to0^+$, these kernels converge to $K_0(t)=-i e^{-iE|t|}/(2E)$ pointwise and uniformly
on every bounded set of times, but not uniformly on the whole real line.

The only denominator zero below the real axis is $E-i\delta$; the only one above is $-E+i\delta$.
For $t>0$, the exponential factors of $K_\delta(t)$ and $K_0(t)$ are $e^{-iE_\delta t}$ and
$e^{-iEt}$, respectively. For $t<0$, they are $e^{iE_\delta t}$ and $e^{iEt}$.

Source: R. P. Feynman, *The Theory of Positrons*, Physical Review 76 (1949), 749–759,
Eq. (17), p. 752, and §6, Eqs. (31)–(33), p. 757, for the physical prescription motivating
this scalar formulation. https://doi.org/10.1103/PhysRev.76.749. -/
public theorem feynman_polePrescription {E : ℝ} (hE : 0 < E) :
    let energy : ℝ → ℂ := fun δ => (E : ℂ) - Complex.I * (δ : ℂ)
    let integrand : ℝ → ℝ → ℝ → ℂ := fun δ t p =>
      Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) / ((p : ℂ) ^ 2 - energy δ ^ 2)
    let K : ℝ → ℝ → ℂ := fun δ t => (1 / (2 * (Real.pi : ℂ))) * ∫ p : ℝ, integrand δ t p
    let K₀ : ℝ → ℂ := fun t =>
      -Complex.I / (2 * (E : ℂ)) * Complex.exp (-Complex.I * (E : ℂ) * ((|t| : ℝ) : ℂ))
    (∀ δ : ℝ, 0 < δ → δ < E → ∀ t : ℝ,
      Integrable (integrand δ t) volume ∧
      K δ t = -Complex.I / (2 * energy δ) *
        Complex.exp (-Complex.I * energy δ * ((|t| : ℝ) : ℂ))) ∧
    (∀ t : ℝ, Tendsto (fun δ => K δ t) (𝓝[>] 0) (𝓝 (K₀ t))) ∧
    (∀ s : Set ℝ, Bornology.IsBounded s → TendstoUniformlyOn K K₀ (𝓝[>] 0) s) ∧
    (¬ TendstoUniformly K K₀ (𝓝[>] 0)) ∧
    (∀ δ : ℝ, 0 < δ → δ < E →
      (∀ z : ℂ, (z ^ 2 - energy δ ^ 2 = 0 ∧ z.im < 0) ↔ z = energy δ) ∧
      (energy δ).re = E ∧ (energy δ).im = -δ ∧
      (∀ z : ℂ, (z ^ 2 - energy δ ^ 2 = 0 ∧ 0 < z.im) ↔ z = -energy δ) ∧
      (-energy δ).re = -E ∧ (-energy δ).im = δ ∧
      (∀ t : ℝ, 0 < t →
        K δ t = -Complex.I / (2 * energy δ) *
          Complex.exp (-Complex.I * energy δ * (t : ℂ)) ∧
        K₀ t = -Complex.I / (2 * (E : ℂ)) *
          Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ))) ∧
      (∀ t : ℝ, t < 0 →
        K δ t = -Complex.I / (2 * energy δ) *
          Complex.exp (Complex.I * energy δ * (t : ℂ)) ∧
        K₀ t = -Complex.I / (2 * (E : ℂ)) *
          Complex.exp (Complex.I * (E : ℂ) * (t : ℂ)))) := by
  intro energy integrand K K₀
  have him (δ : ℝ) : (energy δ).im = -δ := by simp [energy]
  have hlow {δ : ℝ} (hδ : 0 < δ) : (energy δ).im < 0 := by simpa [him] using hδ
  have heq {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : K δ t =
      -I / (2 * energy δ) * exp (-I * energy δ * ↑|t|) :=
    pole_integral (hlow hδ) t
  have hK : K =ᶠ[𝓝[>] 0] poleKernel E := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact funext (heq hδ)
  have hzero : K₀ = poleKernel E 0 := by
    ext t : 1
    simp [K₀, poleKernel]
  have hu (s : Set ℝ) (hs : Bornology.IsBounded s) :
      TendstoUniformlyOn K K₀ (𝓝[>] 0) s := by
    rw [hzero]
    exact (pole_uniform_on hE hs).congr (hK.mono fun _ h _ _ => congrFun h.symm _)
  refine ⟨fun _ hδ _ t => ⟨propagator_integrable (hlow hδ) t, heq hδ t⟩,
    fun t => (hu {t} isCompact_singleton.isBounded).tendsto_at (mem_singleton _), hu, ?_, ?_⟩
  · rw [hzero, tendstoUniformly_congr hK]
    exact pole_not_uniform hE
  intro δ hδ _
  have hminus : ∀ z : ℂ, z ^ 2 - energy δ ^ 2 = 0 ↔ z = energy δ ∨ z = -energy δ := by
    intro z
    rw [sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  refine ⟨?_, by simp [energy], him δ, ?_, by simp [energy], by simp [energy], ?_, ?_⟩
  · intro z
    rw [hminus]
    constructor
    · rintro ⟨h | h, hi⟩
      · exact h
      · simp [h, him, hδ.not_gt] at hi
    · rintro rfl
      exact ⟨Or.inl rfl, hlow hδ⟩
  · intro z
    rw [hminus]
    constructor
    · rintro ⟨h | h, hi⟩
      · exact ((hlow hδ).not_gt (h ▸ hi)).elim
      · exact h
    · rintro rfl
      exact ⟨Or.inr rfl, by simp [him, hδ]⟩
  · intro t ht
    rw [heq hδ, abs_of_pos ht]
    simp [K₀, abs_of_pos ht]
  · intro t ht
    rw [heq hδ, abs_of_neg ht]
    simp [K₀, abs_of_neg ht]

end WantedExt.Physics
