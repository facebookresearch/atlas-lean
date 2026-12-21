/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import MathlibExt.Analysis.SpecialFunctions.IntegralSincSqHalfLine

/-!
# First-order transition probability

The squared norm of the time integral of a complex phase is a rescaled squared sinc.
Its mass follows by rescaling the half-line integral, and its long-time limit follows from
the pointwise convergence theorem for dilated peak functions.
-/

open MeasureTheory Filter
open scoped Topology

namespace WantedExt.Physics

-- The real `2` is written as a cast of the natural number `2`: a real numeral `2` elaborates
-- through `instOfNatAtLeastTwo`, whose proof argument Lean abstracts into a private auxiliary
-- lemma of this definition, and its name changes whenever the definition moves.
public noncomputable def firstOrderTransitionKernel (t x : ℝ) : ℝ :=
  t ^ 2 * Real.sinc (x * t / ((2 : ℕ) : ℝ)) ^ 2

-- Off resonance, cancel the time factor in the denominator of sinc.
private lemma kernel_off_zero {t x : ℝ} (ht : 0 < t) (hx : x ≠ 0) :
    firstOrderTransitionKernel t x = Real.sin (x * t / 2) ^ 2 / (x / 2) ^ 2 := by
  change t ^ 2 * Real.sinc (x * t / 2) ^ 2 = _
  rw [Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero hx ht.ne') two_ne_zero)]
  field_simp

-- The primitive of the complex phase gives a chord of the unit circle.
private lemma kernel_eq_norm_sq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    firstOrderTransitionKernel t x =
      ‖∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * ((x * s : ℝ) : ℂ))‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [firstOrderTransitionKernel, Complex.real_smul, abs_of_pos ht]
  simp_rw [Complex.ofReal_mul, ← mul_assoc]
  rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx)),
    kernel_off_zero ht hx]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, norm_div, mul_assoc,
    ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Complex.norm_I,
    Complex.norm_real, one_mul, div_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

-- Reflect the known half-line integral; the different value of sinc at zero is immaterial.
open MathlibExt.Analysis.SpecialFunctions.IntegralSincSqHalfLineWanted in
private lemma integral_sinc_sq : (∫ x : ℝ, Real.sinc x ^ 2) = Real.pi := by
  have even (x : ℝ) : Real.sinc |x| = Real.sinc x := by
    rcases abs_choice x with h | h <;> simp [h]
  have h := integral_comp_abs (f := fun x : ℝ => Real.sinc x ^ 2)
  simp only [even] at h
  have hhalf : (∫ x in Set.Ioi (0 : ℝ), Real.sinc x ^ 2) = Real.pi / 2 := by
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
      integral_sin_div_sq_Ioi_eq_pi_div_two
    rw [Real.sinc_of_ne_zero (ne_of_gt hx)]
  linarith

-- Dilation by t/2 contributes the reciprocal Jacobian 2/t.
private lemma integral_kernel {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, firstOrderTransitionKernel t x) = 2 * Real.pi * t := by
  change (∫ x : ℝ, t ^ 2 * Real.sinc (x * t / 2) ^ 2) = _
  simp_rw [mul_div_assoc]
  rw [integral_const_mul, Measure.integral_comp_mul_right (fun x : ℝ => Real.sinc x ^ 2) (t / 2),
    integral_sinc_sq, abs_of_pos (by positivity), smul_eq_mul]
  field_simp

-- Multiplication by the radius still leaves an inverse-radius bound at infinity.
private lemma sinc_sq_decay :
    Tendsto (fun x : ℝ => ‖x‖ * Real.sinc x ^ 2) (Bornology.cobounded ℝ) (𝓝 0) := by
  apply squeeze_zero (fun x => mul_nonneg (norm_nonneg _) (sq_nonneg _)) _
    (tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℝ)))
  intro x
  change ‖x‖ * Real.sinc x ^ 2 ≤ ‖x‖⁻¹
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  calc
    ‖x‖ * Real.sinc x ^ 2 = Real.sin x ^ 2 / ‖x‖ := by
      rw [Real.norm_eq_abs, Real.sinc_of_ne_zero hx, div_pow, ← sq_abs x]
      field_simp
    _ ≤ ‖x‖⁻¹ := by
      simpa only [one_div] using div_le_div_of_nonneg_right (Real.sin_sq_le_one x) (norm_nonneg x)

/-- **Long-time limit of the first-order transition probability.**
For real $t>0$ and $x\in\mathbb R$, put $F_t(x)=t^2\operatorname{sinc}^2(xt/2)$,
where $\operatorname{sinc}(u)=\sin(u)/u$ for $u\ne0$ and $\operatorname{sinc}(0)=1$.
Then $F_t(x)=|\int_0^t e^{ixs}\,ds|^2$. In particular, $F_t(0)=t^2$ and
$F_t(x)=\sin^2(xt/2)/(x/2)^2$ for $x\ne0$. Its total mass is $\int_{\mathbb R}F_t(x)\,dx=2\pi t$.
For every Lebesgue-integrable $g:\mathbb R\to\mathbb R$ and every point $\omega_0$
at which $g$ is continuous,
$t^{-1}\int_{\mathbb R}g(\omega)F_t(\omega-\omega_0)\,d\omega\to2\pi g(\omega_0)$ as $t\to+\infty$.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, §§9–5 and 9–6, Eqs. (9.51)–(9.55), for the perturbative
line shape and the physical intensity average.
[Official edition](https://www.feynmanlectures.caltech.edu/III_09.html#Ch9-S6).

Source: C. Heil, *Approximate Identities*, §1.5.2 (the Fejér kernel) and §1.5.4, p. 45,
the extension after Theorem 1.58, for the pointwise limit on the real line.
[Author's notes](https://people.math.gatech.edu/~heil/7338/fall09/approxid.pdf). -/
public theorem firstOrderTransitionProbability_longTime :
    (∀ (t : ℝ), 0 < t →
      (∀ (x : ℝ), firstOrderTransitionKernel t x =
        ‖∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * ((x * s : ℝ) : ℂ))‖ ^ 2) ∧
      firstOrderTransitionKernel t 0 = t ^ 2 ∧
      (∀ (x : ℝ), x ≠ 0 → firstOrderTransitionKernel t x =
        Real.sin (x * t / 2) ^ 2 / (x / 2) ^ 2) ∧
      (∫ x : ℝ, firstOrderTransitionKernel t x) = 2 * Real.pi * t) ∧
    (∀ (g : ℝ → ℝ) (ω₀ : ℝ), Integrable g volume → ContinuousAt g ω₀ →
      Tendsto (fun t : ℝ => (1 / t) * ∫ ω : ℝ, g ω * firstOrderTransitionKernel t (ω - ω₀))
        atTop (𝓝 (2 * Real.pi * g ω₀))) := by
  constructor
  · intro t ht
    exact ⟨kernel_eq_norm_sq ht, by simp [firstOrderTransitionKernel], fun _ => kernel_off_zero ht,
      integral_kernel ht⟩
  intro g a hg hc
  -- Apply the peak-function theorem to the unit-mass profile, with dilation parameter t/2.
  have peak := tendsto_integral_comp_smul_smul_of_integrable'
    (φ := fun u : ℝ => Real.sinc u ^ 2 / Real.pi) (fun u => by positivity)
    (by rw [integral_div, integral_sinc_sq, div_self Real.pi_ne_zero])
    (by simpa only [Module.finrank_self, pow_one, ← mul_div_assoc, zero_div] using
          sinc_sq_decay.div_const Real.pi) hg hc
  have rescale : Tendsto (fun t : ℝ => t / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  refine ((peak.comp rescale).const_mul (2 * Real.pi)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, Module.finrank_self, pow_one, smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change 2 * Real.pi * (t / 2 * (Real.sinc (t / 2 * (a - x)) ^ 2 / Real.pi) * g x) =
    1 / t * (g x * (t ^ 2 * Real.sinc ((x - a) * t / 2) ^ 2))
  rw [show t / 2 * (a - x) = -((x - a) * t / 2) by ring, Real.sinc_neg]
  field_simp

end WantedExt.Physics
