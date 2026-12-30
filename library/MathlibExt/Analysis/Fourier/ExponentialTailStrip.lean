/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.FourierLaplace
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Topology.Bornology.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Holomorphy and decay between two exponential tail rates

Let `u : ℝ → ℂ` be measurable with `‖u x‖ ≤ C e^{-a x}` for `x ≤ 0` and `‖u x‖ ≤ C e^{-b x}` for
`x ≥ 0`, where `a < b`. Then the transform `F z = (2π)⁻¹ ∫ u x e^{-i x z} dx` converges absolutely
on the strip `a < Im z < b`, is holomorphic there, and tends to zero at infinity within every
closed substrip `a + ε ≤ Im z ≤ b - ε`.

## Main results

* `holomorphy_and_decay_of_exponential_tail_bounds`: absolute convergence, holomorphy and decay
  of `F` on the strip, with no assumption on the rates `a`, `b` or the constant `C`.
* `holomorphy_and_decay_between_exponential_tail_rates`: the same under `a < b` and `C > 0`, as the
  target states it.

## References

* [V. Ivrii, *Partial Differential Equations* (Appendix 5.2.B, p. 191)][ivrii2021pde]
  (not read; unverified)
-/

namespace MathlibExt.Analysis.Fourier.ExponentialTailStripWanted

open MeasureTheory Filter Topology Set
open scoped FourierTransform

-- The weight `C e^{c₁ x}` on `x ≤ 0` and `C e^{c₂ x}` on `x > 0`.
private noncomputable def tail (C c₁ c₂ : ℝ) (x : ℝ) : ℝ :=
  C * ((Iic 0).indicator (fun x => Real.exp (c₁ * x)) x +
    (Ioi 0).indicator (fun x => Real.exp (c₂ * x)) x)

private lemma tail_measurable (C c₁ c₂ : ℝ) : Measurable (tail C c₁ c₂) :=
  measurable_const.mul
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.indicator
      measurableSet_Iic).add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.indicator
        measurableSet_Ioi))

private lemma integrable_tail {c₁ c₂ : ℝ} (h₁ : 0 < c₁) (h₂ : c₂ < 0) (C : ℝ) :
    Integrable (tail C c₁ c₂) :=
  (((integrableOn_exp_mul_Iic h₁ 0).integrable_indicator measurableSet_Iic).add
    ((integrableOn_exp_mul_Ioi h₂ 0).integrable_indicator measurableSet_Ioi)).const_mul C

-- `|x| e^{c x} ≤ (2 / c) e^{c x / 2}` for `x ≤ 0` and `c > 0`.
private lemma abs_mul_exp_le_of_nonpos {c x : ℝ} (hc : 0 < c) (hx : x ≤ 0) :
    |x| * Real.exp (c * x) ≤ 2 / c * Real.exp (c / 2 * x) := by
  have h := Real.add_one_le_exp (-(c / 2 * x))
  have hx' : |x| = -x := abs_of_nonpos hx
  have key : |x| ≤ 2 / c * Real.exp (-(c / 2 * x)) := by
    rw [hx', div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [Real.exp_pos (-(c / 2 * x))]
  calc |x| * Real.exp (c * x) ≤ 2 / c * Real.exp (-(c / 2 * x)) * Real.exp (c * x) :=
        mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
    _ = 2 / c * Real.exp (c / 2 * x) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

-- `|x| e^{c x} ≤ (2 / (-c)) e^{c x / 2}` for `x ≥ 0` and `c < 0`.
private lemma abs_mul_exp_le_of_nonneg {c x : ℝ} (hc : c < 0) (hx : 0 ≤ x) :
    |x| * Real.exp (c * x) ≤ 2 / (-c) * Real.exp (c / 2 * x) := by
  have h := abs_mul_exp_le_of_nonpos (c := -c) (x := -x) (neg_pos.2 hc) (neg_nonpos.2 hx)
  rw [abs_neg] at h
  convert h using 3 <;> ring

private lemma integrable_abs_mul_tail {c₁ c₂ : ℝ} (h₁ : 0 < c₁) (h₂ : c₂ < 0) (C : ℝ) :
    Integrable (fun x : ℝ => |x| * tail C c₁ c₂ x) := by
  have hM := integrable_tail (half_pos h₁) (by linarith : c₂ / 2 < 0)
    (|C| * max (2 / c₁) (2 / (-c₂)))
  refine hM.mono' ((continuous_abs.measurable.mul (tail_measurable C c₁ c₂)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have hm₁ : 2 / c₁ ≤ max (2 / c₁) (2 / (-c₂)) := le_max_left _ _
  have hm₂ : 2 / (-c₂) ≤ max (2 / c₁) (2 / (-c₂)) := le_max_right _ _
  have hM0 : 0 ≤ max (2 / c₁) (2 / (-c₂)) := le_trans (div_pos two_pos h₁).le hm₁
  simp only [tail, Real.norm_eq_abs]
  rcases le_or_gt x 0 with hx | hx
  · rw [indicator_of_mem (show x ∈ Iic 0 from hx), indicator_of_notMem (show x ∉ Ioi 0 from
      not_lt.2 hx), indicator_of_mem (show x ∈ Iic 0 from hx),
      indicator_of_notMem (show x ∉ Ioi 0 from not_lt.2 hx), add_zero, add_zero]
    rw [abs_mul, abs_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |x| * (|C| * Real.exp (c₁ * x)) = |C| * (|x| * Real.exp (c₁ * x)) := by ring
      _ ≤ |C| * (2 / c₁ * Real.exp (c₁ / 2 * x)) :=
          mul_le_mul_of_nonneg_left (abs_mul_exp_le_of_nonpos h₁ hx) (abs_nonneg C)
      _ ≤ |C| * (max (2 / c₁) (2 / (-c₂)) * Real.exp (c₁ / 2 * x)) := by
          gcongr
      _ = |C| * max (2 / c₁) (2 / (-c₂)) * Real.exp (c₁ / 2 * x) := by ring
  · rw [indicator_of_notMem (show x ∉ Iic 0 from not_le.2 hx),
      indicator_of_mem (show x ∈ Ioi 0 from hx), indicator_of_notMem (show x ∉ Iic 0 from
      not_le.2 hx), indicator_of_mem (show x ∈ Ioi 0 from hx), zero_add, zero_add]
    rw [abs_mul, abs_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |x| * (|C| * Real.exp (c₂ * x)) = |C| * (|x| * Real.exp (c₂ * x)) := by ring
      _ ≤ |C| * (2 / (-c₂) * Real.exp (c₂ / 2 * x)) :=
          mul_le_mul_of_nonneg_left (abs_mul_exp_le_of_nonneg h₂ hx.le) (abs_nonneg C)
      _ ≤ |C| * (max (2 / c₁) (2 / (-c₂)) * Real.exp (c₂ / 2 * x)) := by
          gcongr
      _ = |C| * max (2 / c₁) (2 / (-c₂)) * Real.exp (c₂ / 2 * x) := by ring

-- The norm of the integrand.
private lemma norm_integrand (u : ℝ → ℂ) (x : ℝ) (z : ℂ) :
    ‖u x * Complex.exp (-(Complex.I * x * z))‖ = ‖u x‖ * Real.exp (x * z.im) := by
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, Complex.mul_im]

-- Between two heights `y₁ ≤ y ≤ y₂`, the weighted size of `u` is bounded by the tail weight.
private lemma norm_mul_exp_le {u : ℝ → ℂ} {a b C : ℝ}
    (hneg : ∀ x : ℝ, x ≤ 0 → ‖u x‖ ≤ C * Real.exp (-a * x))
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖u x‖ ≤ C * Real.exp (-b * x)) {y₁ y₂ y : ℝ}
    (hy₁ : y₁ ≤ y) (hy₂ : y ≤ y₂) (x : ℝ) :
    ‖u x‖ * Real.exp (x * y) ≤ tail C (y₁ - a) (y₂ - b) x := by
  simp only [tail]
  rcases le_or_gt x 0 with hx | hx
  · rw [indicator_of_mem (show x ∈ Iic 0 from hx),
      indicator_of_notMem (show x ∉ Ioi 0 from not_lt.2 hx), add_zero]
    calc ‖u x‖ * Real.exp (x * y) ≤ C * Real.exp (-a * x) * Real.exp (x * y₁) :=
          mul_le_mul (hneg x hx) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
            ((norm_nonneg _).trans (hneg x hx))
      _ = C * Real.exp ((y₁ - a) * x) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
  · rw [indicator_of_notMem (show x ∉ Iic 0 from not_le.2 hx),
      indicator_of_mem (show x ∈ Ioi 0 from hx), zero_add]
    calc ‖u x‖ * Real.exp (x * y) ≤ C * Real.exp (-b * x) * Real.exp (x * y₂) :=
          mul_le_mul (hpos x hx.le) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
            ((norm_nonneg _).trans (hpos x hx.le))
      _ = C * Real.exp ((y₂ - b) * x) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf

private lemma aestronglyMeasurable_integrand {u : ℝ → ℂ} (hu : AEStronglyMeasurable u volume)
    (z : ℂ) : AEStronglyMeasurable (fun x : ℝ => u x * Complex.exp (-(Complex.I * x * z))) :=
  hu.mul (Continuous.aestronglyMeasurable (by fun_prop))

private lemma integrable_integrand {u : ℝ → ℂ} (hu : AEStronglyMeasurable u volume) {a b C : ℝ}
    (hneg : ∀ x : ℝ, x ≤ 0 → ‖u x‖ ≤ C * Real.exp (-a * x))
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖u x‖ ≤ C * Real.exp (-b * x)) {z : ℂ} (ha : a < z.im)
    (hb : z.im < b) :
    Integrable (fun x : ℝ => u x * Complex.exp (-(Complex.I * x * z))) :=
  (integrable_tail (sub_pos.2 ha) (sub_neg.2 hb) C).mono' (aestronglyMeasurable_integrand hu z)
    (Eventually.of_forall fun x => by
      rw [norm_integrand]
      exact norm_mul_exp_le hneg hpos le_rfl le_rfl x)

private lemma hasDerivAt_integrand (v : ℂ) (x : ℝ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => v * Complex.exp (-(Complex.I * x * z)))
      (v * (Complex.exp (-(Complex.I * x * z)) * (-(Complex.I * x)))) z := by
  have h : HasDerivAt (fun z : ℂ => -(Complex.I * x * z)) (-(Complex.I * x)) z := by
    have h' := (hasDerivAt_id z).const_mul (-(Complex.I * (x : ℂ)))
    simp only [id, mul_one] at h'
    convert h' using 1
    funext w
    ring
  exact h.cexp.const_mul v

private lemma differentiableOn_integral {u : ℝ → ℂ} (hu : AEStronglyMeasurable u volume)
    {a b C : ℝ} (hneg : ∀ x : ℝ, x ≤ 0 → ‖u x‖ ≤ C * Real.exp (-a * x))
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖u x‖ ≤ C * Real.exp (-b * x)) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ x : ℝ, u x * Complex.exp (-(Complex.I * x * z)))
      {z : ℂ | a < z.im ∧ z.im < b} := by
  intro z₀ hz₀
  obtain ⟨ha, hb⟩ := hz₀
  set δ := min (z₀.im - a) (b - z₀.im) / 2 with hδdef
  have hmin₁ : min (z₀.im - a) (b - z₀.im) ≤ z₀.im - a := min_le_left _ _
  have hmin₂ : min (z₀.im - a) (b - z₀.im) ≤ b - z₀.im := min_le_right _ _
  have hmin : 0 < min (z₀.im - a) (b - z₀.im) := lt_min (by linarith) (by linarith)
  have hδ : 0 < δ := by positivity
  have hmem : ∀ z ∈ Metric.ball z₀ δ, z₀.im - δ ≤ z.im ∧ z.im ≤ z₀.im + δ := by
    intro z hz
    have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      simpa using Complex.abs_im_le_norm (z - z₀)
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h2 := abs_le.1 (h1.trans hz.le)
    constructor <;> linarith [h2.1, h2.2]
  have hbound : ∀ᵐ x ∂(volume : Measure ℝ), ∀ z ∈ Metric.ball z₀ δ,
      ‖u x * (Complex.exp (-(Complex.I * x * z)) * (-(Complex.I * x)))‖ ≤
        |x| * tail C (z₀.im - δ - a) (z₀.im + δ - b) x := by
    refine Eventually.of_forall fun x z hz => ?_
    obtain ⟨h1, h2⟩ := hmem z hz
    have hn : ‖u x * (Complex.exp (-(Complex.I * x * z)) * (-(Complex.I * x)))‖ =
        |x| * (‖u x‖ * Real.exp (x * z.im)) := by
      rw [← mul_assoc, norm_mul, norm_integrand, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      ring
    rw [hn]
    exact mul_le_mul_of_nonneg_left (norm_mul_exp_le hneg hpos h1 h2 x) (abs_nonneg x)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z x => u x * Complex.exp (-(Complex.I * x * z)))
    (F' := fun z x => u x * (Complex.exp (-(Complex.I * x * z)) * (-(Complex.I * x))))
    (bound := fun x => |x| * tail C (z₀.im - δ - a) (z₀.im + δ - b) x)
    (Metric.ball_mem_nhds z₀ hδ)
    (Eventually.of_forall fun z => aestronglyMeasurable_integrand hu z)
    (integrable_integrand hu hneg hpos ha hb)
    (hu.mul (Continuous.aestronglyMeasurable (by fun_prop))) hbound
    (integrable_abs_mul_tail (by linarith) (by linarith) C)
    (Eventually.of_forall fun x z _ => hasDerivAt_integrand (u x) x z)
  exact key.2.differentiableAt.differentiableWithinAt

-- `|e^p - e^q| ≤ |p - q| e^{max p q}`.
private lemma abs_exp_sub_exp_le (p q : ℝ) :
    |Real.exp p - Real.exp q| ≤ |p - q| * Real.exp (max p q) := by
  rcases le_total q p with h | h
  · have h1 := Real.add_one_le_exp (q - p)
    have h2 : Real.exp q = Real.exp p * Real.exp (q - p) := by
      rw [← Real.exp_add]
      ring_nf
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h),
      max_eq_left h, h2]
    nlinarith [Real.exp_pos p]
  · have h1 := Real.add_one_le_exp (p - q)
    have h2 : Real.exp p = Real.exp q * Real.exp (p - q) := by
      rw [← Real.exp_add]
      ring_nf
    rw [abs_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 h)), abs_of_nonpos (sub_nonpos.2 h),
      max_eq_right h, h2]
    nlinarith [Real.exp_pos q]

-- The integral as a Fourier integral of the weighted function `x ↦ u x e^{x Im z}`.
private lemma integral_eq_fourier (u : ℝ → ℂ) (z : ℂ) :
    ∫ x : ℝ, u x * Complex.exp (-(Complex.I * x * z)) =
      ∫ x : ℝ, 𝐞 (-(x * (z.re / (2 * Real.pi)))) • (u x * (Real.exp (x * z.im) : ℂ)) := by
  congr 1
  funext x
  have hr : (2 * Real.pi * -(x * (z.re / (2 * Real.pi))) : ℝ) = -(x * z.re) := by
    field_simp
  rw [Circle.smul_def, Real.fourierChar_apply, hr, smul_eq_mul, Complex.ofReal_exp,
    mul_left_comm, ← Complex.exp_add]
  congr 2
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private lemma tendsto_integral_cobounded {u : ℝ → ℂ} (hu : AEStronglyMeasurable u volume)
    {a b C : ℝ} (hneg : ∀ x : ℝ, x ≤ 0 → ‖u x‖ ≤ C * Real.exp (-a * x))
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖u x‖ ≤ C * Real.exp (-b * x)) {ε : ℝ} (hε : 0 < ε)
    (hab : a + ε ≤ b - ε) :
    Tendsto (fun z : ℂ => ∫ x : ℝ, u x * Complex.exp (-(Complex.I * x * z)))
      (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | a + ε ≤ z.im ∧ z.im ≤ b - ε}) (𝓝 0) := by
  set y₁ := a + ε with hy₁
  set y₂ := b - ε with hy₂
  set S := {z : ℂ | y₁ ≤ z.im ∧ z.im ≤ y₂} with hS
  -- the weighted functions and their Fourier integrals
  let g : ℝ → ℝ → ℂ := fun y x => u x * (Real.exp (x * y) : ℂ)
  let R : ℝ → ℝ → ℂ := fun y w => ∫ x : ℝ, 𝐞 (-(x * w)) • g y x
  have hg_meas : ∀ y, AEStronglyMeasurable (g y) volume := fun y =>
    hu.mul (Continuous.aestronglyMeasurable (by fun_prop))
  have hc₁ : y₁ - a = ε := by rw [hy₁]; ring
  have hc₂ : y₂ - b = -ε := by rw [hy₂]; ring
  have hg_norm : ∀ y x, ‖g y x‖ = ‖u x‖ * Real.exp (x * y) := fun y x => by
    simp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hg_int : ∀ y, y₁ ≤ y → y ≤ y₂ → Integrable (g y) := fun y h1 h2 =>
    (integrable_tail (c₁ := y₁ - a) (c₂ := y₂ - b) (by linarith) (by linarith) C).mono'
      (hg_meas y)
      (Eventually.of_forall fun x => by rw [hg_norm]; exact norm_mul_exp_le hneg hpos h1 h2 x)
  -- the Lipschitz bound in the height
  set L := ∫ x : ℝ, |x| * tail C ε (-ε) x with hL
  have hL_int : Integrable (fun x : ℝ => |x| * tail C ε (-ε) x) :=
    integrable_abs_mul_tail hε (by linarith) C
  have hdiff : ∀ y y', y₁ ≤ y → y ≤ y₂ → y₁ ≤ y' → y' ≤ y₂ → ∀ w,
      ‖R y w - R y' w‖ ≤ |y - y'| * L := by
    intro y y' h1 h2 h1' h2' w
    have hi : ∀ t, y₁ ≤ t → t ≤ y₂ → Integrable (fun x : ℝ => 𝐞 (-(x * w)) • g t x) :=
      fun t ht1 ht2 => (hg_int t ht1 ht2).norm.mono' ((Continuous.aestronglyMeasurable
        (by fun_prop)).smul (hg_meas t)) (Eventually.of_forall fun x => by
          rw [Circle.norm_smul])
    simp only [R]
    rw [← integral_sub (hi y h1 h2) (hi y' h1' h2'), hL, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hL_int.const_mul _) (Eventually.of_forall fun x => ?_)
    rw [← smul_sub, Circle.norm_smul]
    simp only [g]
    rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have htail : tail C ε (-ε) x = tail C (y₁ - a) (y₂ - b) x := by rw [hc₁, hc₂]
    have hmax : ‖u x‖ * Real.exp (max (x * y) (x * y')) ≤ tail C ε (-ε) x := by
      rw [htail]
      rcases le_total (x * y') (x * y) with hm | hm
      · rw [max_eq_left hm]
        exact norm_mul_exp_le hneg hpos h1 h2 x
      · rw [max_eq_right hm]
        exact norm_mul_exp_le hneg hpos h1' h2' x
    calc ‖u x‖ * |Real.exp (x * y) - Real.exp (x * y')|
        ≤ ‖u x‖ * (|x * y - x * y'| * Real.exp (max (x * y) (x * y'))) :=
          mul_le_mul_of_nonneg_left (abs_exp_sub_exp_le _ _) (norm_nonneg _)
      _ = |y - y'| * |x| * (‖u x‖ * Real.exp (max (x * y) (x * y'))) := by
          rw [← mul_sub, abs_mul]
          ring
      _ ≤ |y - y'| * |x| * tail C ε (-ε) x :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = |y - y'| * (|x| * tail C ε (-ε) x) := by ring
  -- the real part of `z / (2π)` tends to infinity on the strip
  have hre : Tendsto (fun z : ℂ => z.re / (2 * Real.pi)) (Bornology.cobounded ℂ ⊓ 𝓟 S)
      (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    set M := max |y₁| |y₂| with hM
    have hlow : Tendsto (fun z : ℂ => (‖z‖ + -M) / (2 * Real.pi))
        (Bornology.cobounded ℂ ⊓ 𝓟 S) atTop :=
      ((tendsto_norm_cobounded_atTop.mono_left inf_le_left).atTop_add
        (tendsto_const_nhds (x := -M))).atTop_div_const (by positivity)
    refine tendsto_atTop_mono' _ ?_ hlow
    filter_upwards [mem_inf_of_right (mem_principal_self S)] with z hz
    have him : |z.im| ≤ M := by
      rcases hz with ⟨h1, h2⟩
      rw [hM, abs_le]
      constructor
      · have := neg_abs_le y₁
        have := le_max_left |y₁| |y₂|
        linarith
      · have := le_abs_self y₂
        have := le_max_right |y₁| |y₂|
        linarith
    have h3 := Complex.norm_le_abs_re_add_abs_im z
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    gcongr
    linarith
  -- the uniform estimate
  rw [Metric.tendsto_nhds]
  intro η hη
  set h := η / (2 * (|L| + 1)) with hh
  have hh_pos : 0 < h := by positivity
  set N : ℕ := ⌈(y₂ - y₁) / h⌉₊ + 1 with hN
  have hN_pos : (0 : ℝ) < N := by positivity
  set d := (y₂ - y₁) / N with hd
  have hy₁₂ : y₁ ≤ y₂ := hab
  have hd_nonneg : 0 ≤ d := div_nonneg (by linarith) hN_pos.le
  have hd_le : d ≤ h := by
    rw [hd, div_le_iff₀ hN_pos]
    have := Nat.le_ceil ((y₂ - y₁) / h)
    have h' : (y₂ - y₁) / h ≤ N := by
      rw [hN]; push_cast; linarith
    rw [div_le_iff₀ hh_pos] at h'
    linarith
  set yk : ℕ → ℝ := fun k => y₁ + k * d with hyk
  have hyk_mem : ∀ k ∈ Finset.range (N + 1), y₁ ≤ yk k ∧ yk k ≤ y₂ := by
    intro k hk
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine ⟨by simp only [yk]; nlinarith, ?_⟩
    have : (N : ℝ) * d = y₂ - y₁ := by rw [hd]; field_simp
    simp only [yk]
    nlinarith
  have hRL : ∀ᶠ w in cocompact ℝ, ∀ k ∈ Finset.range (N + 1), ‖R (yk k) w‖ < η / 2 :=
    (Finset.range (N + 1)).eventually_all.2 fun k _ => by
      have := (Real.tendsto_integral_exp_smul_cocompact (g (yk k))).eventually
        (Metric.ball_mem_nhds (0 : ℂ) (half_pos hη))
      filter_upwards [this] with w hw
      simpa [R, dist_eq_norm] using hw
  filter_upwards [hre.eventually hRL, mem_inf_of_right (mem_principal_self S)] with z hz hzS
  obtain ⟨hz1, hz2⟩ := hzS
  -- a grid height within `h` of `Im z`
  obtain ⟨k, hk, hk_close⟩ : ∃ k ∈ Finset.range (N + 1), |z.im - yk k| ≤ h := by
    rcases hd_nonneg.lt_or_eq with hd_pos | hd_zero
    · set t := (z.im - y₁) / d with ht
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hd_pos.le
      have htN : t ≤ N := by
        rw [ht, div_le_iff₀ hd_pos]
        have : (N : ℝ) * d = y₂ - y₁ := by rw [hd]; field_simp
        linarith
      refine ⟨⌊t⌋₊, Finset.mem_range.2 (Nat.lt_succ_iff.2 (Nat.floor_le_of_le htN)), ?_⟩
      have h1 := Nat.floor_le ht0
      have h2 := Nat.lt_floor_add_one t
      have htd : t * d = z.im - y₁ := by rw [ht]; field_simp
      rw [abs_le]
      simp only [yk]
      constructor
      · nlinarith
      · nlinarith
    · refine ⟨0, Finset.mem_range.2 (Nat.succ_pos N), ?_⟩
      have : y₂ - y₁ = 0 := by
        have : (N : ℝ) * d = y₂ - y₁ := by rw [hd]; field_simp
        rw [← this, ← hd_zero, mul_zero]
      simp only [yk, CharP.cast_eq_zero, zero_mul, add_zero]
      rw [abs_le]
      constructor <;> linarith
  obtain ⟨hyk1, hyk2⟩ := hyk_mem k hk
  have hRk := hz k hk
  have hdk := hdiff z.im (yk k) hz1 hz2 hyk1 hyk2 (z.re / (2 * Real.pi))
  rw [dist_zero_right, integral_eq_fourier]
  change ‖R z.im (z.re / (2 * Real.pi))‖ < η
  have hLh : |z.im - yk k| * L ≤ η / 2 := by
    calc |z.im - yk k| * L ≤ h * |L| :=
          (mul_le_mul_of_nonneg_left (le_abs_self L) (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hk_close (abs_nonneg L))
      _ = η / 2 * (|L| / (|L| + 1)) := by rw [hh]; field_simp
      _ ≤ η / 2 * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = η / 2 := mul_one _
  calc ‖R z.im (z.re / (2 * Real.pi))‖
      ≤ ‖R (yk k) (z.re / (2 * Real.pi))‖ +
          ‖R z.im (z.re / (2 * Real.pi)) - R (yk k) (z.re / (2 * Real.pi))‖ := by
        rw [add_comm]; exact norm_le_norm_sub_add _ _
    _ < η / 2 + η / 2 := add_lt_add_of_lt_of_le hRk (hdk.trans hLh)
    _ = η := add_halves η

-- The normalization of the transform.
private lemma fourierLaplace_div_two_pi (u : ℝ → ℂ) (z : ℂ) :
    Fourier.fourierLaplace u (z / (2 * Real.pi)) =
      ∫ x : ℝ, u x * Complex.exp (-(Complex.I * x * z)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  unfold Fourier.fourierLaplace
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  congr 2
  field_simp


/-- **Holomorphy and decay of the transform under exponential tail bounds.** Let
$u : \mathbb R \to \mathbb C$ be Lebesgue measurable, and let $a$, $b$ and $C$ be real numbers
such that $|u(x)| \le C e^{-ax}$ for $x \le 0$ and $|u(x)| \le C e^{-bx}$ for $x \ge 0$. Put
$F(z) = (2\pi)^{-1} \int_{\mathbb R} u(x) e^{-ixz} \, dx$, that is, $(2\pi)^{-1}$ times the
Fourier–Laplace transform $\int_{\mathbb R} u(x) e^{-2\pi i x w} \, dx$ at $w = z / (2\pi)$.
Then the integral converges absolutely for every $z$ with $a < \operatorname{Im} z < b$, $F$ is
holomorphic on the strip $a < \operatorname{Im} z < b$, and for every $\varepsilon > 0$ with
$a + \varepsilon \le b - \varepsilon$, $F(z) \to 0$ as $|z| \to \infty$ within
$a + \varepsilon \le \operatorname{Im} z \le b - \varepsilon$. Neither $a < b$ nor $C > 0$ is
assumed; when $a \ge b$ the strip is empty. Here measurable means almost everywhere strongly
measurable for Lebesgue measure.

Source: derived here, as a generalisation of the theorem on the repository page
`holomorphy-and-decay-between-two-exponential-tail-rates.md` in the folder
`exponential-tails-and-holomorphic-strips` under
`graph/roadmap/Analysis/harmonic-analysis/fourier-transform/fourier-laplace-transform`, which
assumes $a < b$ and $C > 0$ and credits [V. Ivrii, *Partial Differential Equations* (Appendix
5.2.B, introduction (a), (5.2.B.1)–(5.2.B.2) and the statement immediately following,
p. 191) (not read; unverified)][ivrii2021pde]. -/
public theorem holomorphy_and_decay_of_exponential_tail_bounds {u : ℝ → ℂ}
    (hu : AEStronglyMeasurable u volume) {a b C : ℝ}
    (hneg : ∀ x : ℝ, x ≤ 0 → ‖u x‖ ≤ C * Real.exp (-a * x))
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖u x‖ ≤ C * Real.exp (-b * x)) :
    let F : ℂ → ℂ := fun z =>
      (2 * Real.pi : ℂ)⁻¹ * Fourier.fourierLaplace u (z / (2 * Real.pi))
    (∀ z : ℂ, a < z.im → z.im < b →
        Integrable (fun x : ℝ => u x * Complex.exp (-(Complex.I * x * z)))) ∧
      DifferentiableOn ℂ F {z : ℂ | a < z.im ∧ z.im < b} ∧
      ∀ ε : ℝ, 0 < ε → a + ε ≤ b - ε →
        Tendsto F (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | a + ε ≤ z.im ∧ z.im ≤ b - ε}) (𝓝 0) := by
  intro F
  have hF : F = fun z => (2 * Real.pi : ℂ)⁻¹ *
      ∫ x : ℝ, u x * Complex.exp (-(Complex.I * x * z)) := by
    funext z
    simp only [F, fourierLaplace_div_two_pi]
  refine ⟨fun z ha hb => integrable_integrand hu hneg hpos ha hb, ?_, fun ε hε hab => ?_⟩
  · rw [hF]
    exact (differentiableOn_integral hu hneg hpos).const_mul _
  · rw [hF]
    simpa using (tendsto_integral_cobounded hu hneg hpos hε hab).const_mul
      ((2 * Real.pi : ℂ)⁻¹)

set_option linter.unusedVariables false in
/-- **Holomorphy and decay between two exponential tail rates.** Let $u : \mathbb R \to \mathbb C$
be Lebesgue measurable, and fix real rates $a < b$ and a constant $C > 0$ such that
$|u(x)| \le C e^{-ax}$ for $x \le 0$ and $|u(x)| \le C e^{-bx}$ for $x \ge 0$. Use the transform
$F(z) = (2\pi)^{-1} \int_{\mathbb R} u(x) e^{-ixz} \, dx$, that is, $(2\pi)^{-1}$ times the
Fourier–Laplace transform $\int_{\mathbb R} u(x) e^{-2\pi i x w} \, dx$ at $w = z / (2\pi)$.
V. Ivrii, *Partial Differential Equations* (Appendix 5.2.B, p. 191) (not read; unverified) states
that the integral converges and that $F$ is holomorphic on $a < \operatorname{Im} z < b$, and that
for every $\varepsilon > 0$ with $a + \varepsilon \le b - \varepsilon$, $F(z) \to 0$ as
$|z| \to \infty$ within $a + \varepsilon \le \operatorname{Im} z \le b - \varepsilon$. The target
statement also asks that the integral converge absolutely on that open strip, and it asserts no
convergence on either edge of the strip. Here measurable means almost everywhere strongly
measurable for Lebesgue measure.

Source: [V. Ivrii, *Partial Differential Equations* (Appendix 5.2.B, introduction (a),
(5.2.B.1)–(5.2.B.2) and the statement immediately following,
p. 191) (not read; unverified)][ivrii2021pde]. -/
@[nolint unusedArguments]
public theorem holomorphy_and_decay_between_exponential_tail_rates {u : ℝ → ℂ}
    (hu : AEStronglyMeasurable u volume) {a b C : ℝ} (hab : a < b) (hC : 0 < C)
    (hneg : ∀ x : ℝ, x ≤ 0 → ‖u x‖ ≤ C * Real.exp (-a * x))
    (hpos : ∀ x : ℝ, 0 ≤ x → ‖u x‖ ≤ C * Real.exp (-b * x)) :
    let F : ℂ → ℂ := fun z =>
      (2 * Real.pi : ℂ)⁻¹ * Fourier.fourierLaplace u (z / (2 * Real.pi))
    (∀ z : ℂ, a < z.im → z.im < b →
        Integrable (fun x : ℝ => u x * Complex.exp (-(Complex.I * x * z)))) ∧
      DifferentiableOn ℂ F {z : ℂ | a < z.im ∧ z.im < b} ∧
      ∀ ε : ℝ, 0 < ε → a + ε ≤ b - ε →
        Tendsto F (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | a + ε ≤ z.im ∧ z.im ≤ b - ε}) (𝓝 0) :=
  holomorphy_and_decay_of_exponential_tail_bounds hu hneg hpos

end MathlibExt.Analysis.Fourier.ExponentialTailStripWanted
