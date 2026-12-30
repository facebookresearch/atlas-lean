/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionSums
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Smoothing at scale $T^{\delta}/T$

For a function $f$ and reals $T \ge 1$, $\delta$, let
$\tilde f(u) = T \int \beta\bigl(T(u - v)/T^{\delta}\bigr) f(v)\, dv$, where $\beta$ is the
symmetric bump. This is the smoothing used in Lemma 9.2 of [Guth and Maynard, *New large value
estimates for Dirichlet polynomials*][guth2024largevalues]. Under the hypotheses on $f$ of Section 9
this file proves:

* $\tilde f$ is continuous, nonnegative and vanishes at distance $\ge 2T^{\delta - 1}$ from
  $[1/c, c]$;
* $\int \tilde f \le 4 T^{\delta} \int f$ and $\int \tilde f^2 \le 16 T^{2\delta} \int f^2$;
* $\tilde f(u) \ge T \int_{u - T^{\delta - 1}}^{u + T^{\delta - 1}} f$, and $\tilde f$ grows
  with $\delta$;
* $\hat{\tilde f}(\xi) = \hat f(\xi)\, T^{\delta} \hat\beta(T^{\delta - 1}\xi)$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology
open scoped ContDiff FourierTransform Real Convolution

/-- **The kernel of the smoothing.** $t \mapsto \beta(T t / T^{\delta})$. -/
@[expose] public def affineSmoothKernel (T δ t : ℝ) : ℝ :=
  symBump (T * t / T ^ δ)

/-- **Integrability of the symmetric bump.** The symmetric bump $\beta(x) = \psi(2 - |x|)$ is
integrable on $\mathbb{R}$. -/
public theorem integrable_symBump : Integrable symBump :=
  continuous_symBump.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 2)) fun x hx => by
      refine symBump_eq_zero ?_
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith)

/-- **Mass of the symmetric bump.** $\int \beta \le 4$. -/
public theorem integral_symBump_le : ∫ x, symBump x ≤ 4 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-2) 2) fun x hx => by
    refine symBump_eq_zero ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith]
  refine (setIntegral_mono_on integrable_symBump.integrableOn (integrableOn_const (by simp))
    measurableSet_Icc fun x _ => symBump_le_one x).trans ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
  norm_num

/-- **Nonnegativity of the mass of the symmetric bump.** The symmetric bump $\beta$ satisfies
$\int \beta \ge 0$. -/
public theorem integral_symBump_nonneg : 0 ≤ ∫ x, symBump x :=
  MeasureTheory.integral_nonneg symBump_nonneg

private theorem smoothKernel_eq (T δ t : ℝ) :
    affineSmoothKernel T δ t = symBump ((T / T ^ δ) * t) := by
  unfold affineSmoothKernel
  ring_nf

/-- **Integrability of the smoothing kernel.** For real $T > 0$ and $\delta$, the kernel
$t \mapsto \beta(T t / T^{\delta})$, with $\beta$ the symmetric bump, is integrable on $\mathbb{R}$.
-/
public theorem integrable_smoothKernel {T : ℝ} (hT : 0 < T) (δ : ℝ) :
    Integrable (affineSmoothKernel T δ) := by
  have : affineSmoothKernel T δ = fun t => symBump ((T / T ^ δ) * t) := funext (smoothKernel_eq T δ)
  rw [this]
  exact integrable_symBump.comp_mul_left' (div_pos hT (Real.rpow_pos_of_pos hT δ)).ne'

/-- **Mass of the smoothing kernel.**
$\int \beta(Tt/T^{\delta})\, dt = (T^{\delta}/T) \int \beta$. -/
public theorem integral_smoothKernel {T : ℝ} (hT : 0 < T) (δ : ℝ) :
    ∫ t, affineSmoothKernel T δ t = T ^ δ / T * ∫ x, symBump x := by
  have : affineSmoothKernel T δ = fun t => symBump ((T / T ^ δ) * t) := funext (smoothKernel_eq T δ)
  rw [this, Measure.integral_comp_mul_left, inv_div, smul_eq_mul,
    abs_of_pos (div_pos (Real.rpow_pos_of_pos hT δ) hT)]

/-- **The smoothing as a convolution.** $\tilde f = T \cdot (f * k)$ with
$k(t) = \beta(Tt/T^{\delta})$. -/
public theorem scaleSmoothing_eq_conv (f : ℝ → ℝ) (T δ u : ℝ) :
    scaleSmoothing f T δ u = T * (f ⋆[ContinuousLinearMap.mul ℝ ℝ] affineSmoothKernel T δ) u := by
  rw [convolution_mul, scaleSmoothing]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [affineSmoothKernel]
  ring

namespace AffineHyp

variable {c θ T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}

private theorem integrable_kernel_mul (h : AffineHyp c θ A T S f) (δ u : ℝ) :
    Integrable fun v => symBump (T * (u - v) / T ^ δ) * f v :=
  h.integrable.bdd_mul (c := 1) (by
    have := continuous_symBump.comp (show Continuous fun v : ℝ => T * (u - v) / T ^ δ by
      fun_prop)
    exact this.aestronglyMeasurable)
    (Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (symBump_nonneg _)]
      exact symBump_le_one _)

/-- **Nonnegativity of the smoothing.** Under the hypotheses on $f$, for real $\delta$ and $u$ the
smoothing at scale $1/T$ satisfies $\tilde f(u) = T \int \beta\bigl(T(u - v)/T^{\delta}\bigr) f(v)\,
dv \ge 0$. -/
public theorem scaleSmoothing_nonneg (h : AffineHyp c θ A T S f) (δ u : ℝ) :
    0 ≤ scaleSmoothing f T δ u :=
  mul_nonneg (by linarith [h.one_le]) (MeasureTheory.integral_nonneg fun v =>
    mul_nonneg (symBump_nonneg _) (h.nonneg v))

/-- **Continuity of the smoothing.** Under the hypotheses on $f$, for real $\delta$ the smoothing at
scale $1/T$, $\tilde f(u) = T \int \beta\bigl(T(u - v)/T^{\delta}\bigr) f(v)\, dv$, is continuous in
$u$. -/
public theorem continuous_scaleSmoothing (h : AffineHyp c θ A T S f) (δ : ℝ) :
    Continuous (scaleSmoothing f T δ) := by
  unfold scaleSmoothing
  refine continuous_const.mul (continuous_of_dominated (bound := f)
    (fun u => (h.integrable_kernel_mul δ u).aestronglyMeasurable)
    (fun u => Eventually.of_forall fun v => ?_) h.integrable
    (Eventually.of_forall fun v => ?_))
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (symBump_nonneg _) (h.nonneg v))]
    exact mul_le_of_le_one_left (h.nonneg v) (symBump_le_one _)
  · exact (continuous_symBump.comp (by fun_prop)).mul continuous_const

/-- **Support of the smoothing.** If $\tilde f(u) \ne 0$ then
$u \in [1/c - 2T^{\delta - 1}, c + 2T^{\delta - 1}]$. -/
public theorem scaleSmoothing_supp (h : AffineHyp c θ A T S f) (δ u : ℝ)
    (hu : scaleSmoothing f T δ u ≠ 0) :
    u ∈ Set.Icc (c⁻¹ - 2 * T ^ (δ - 1)) (c + 2 * T ^ (δ - 1)) := by
  have hT : 0 < T := by linarith [h.one_le]
  by_contra hmem
  refine hu ?_
  unfold scaleSmoothing
  rw [integral_eq_zero_of_ae (Eventually.of_forall fun v => ?_), mul_zero]
  by_cases hv : f v = 0
  · simp [hv]
  · have hv' := h.supp v hv
    have hpos : 0 < T ^ (δ - 1) := Real.rpow_pos_of_pos hT _
    have hfar : 2 * T ^ (δ - 1) ≤ |u - v| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
      rcases hmem with hm | hm
      · rw [abs_of_neg (by linarith [hv'.1])]; linarith [hv'.1]
      · rw [abs_of_pos (by linarith [hv'.2])]; linarith [hv'.2]
    have e : T ^ (δ - 1) = T ^ δ / T := Real.rpow_sub_one hT.ne' δ
    have hTd : 0 < T ^ δ := Real.rpow_pos_of_pos hT δ
    have : 2 ≤ |T * (u - v) / T ^ δ| := by
      rw [abs_div, abs_mul, abs_of_pos hT, abs_of_pos hTd, le_div_iff₀ hTd]
      rw [e] at hfar
      have := mul_le_mul_of_nonneg_left hfar hT.le
      calc 2 * T ^ δ = T * (2 * (T ^ δ / T)) := by field_simp
        _ ≤ T * |u - v| := this
    simp [symBump_eq_zero this]

/-- **Mass of the smoothing.** $\int \tilde f = T^{\delta} (\int \beta)(\int f)
\le 4 T^{\delta} \int f$. -/
public theorem integral_scaleSmoothing (h : AffineHyp c θ A T S f) (δ : ℝ) :
    ∫ u, scaleSmoothing f T δ u = T ^ δ * (∫ x, symBump x) * ∫ u, f u := by
  have hT : 0 < T := by linarith [h.one_le]
  simp_rw [scaleSmoothing_eq_conv]
  rw [integral_const_mul, integral_convolution _ h.integrable (integrable_smoothKernel hT δ),
    integral_smoothKernel hT δ]
  simp only [ContinuousLinearMap.mul_apply']
  field_simp

/-- **Mass bound for the smoothing.** $\int \tilde f \le 4 T^{\delta} \int f$. -/
public theorem integral_scaleSmoothing_le (h : AffineHyp c θ A T S f) (δ : ℝ) :
    ∫ u, scaleSmoothing f T δ u ≤ 4 * T ^ δ * ∫ u, f u := by
  have hT : 0 < T := by linarith [h.one_le]
  rw [h.integral_scaleSmoothing δ]
  have h1 := h.integral_nonneg
  have h2 := Real.rpow_pos_of_pos hT δ
  have h3 := mul_le_mul_of_nonneg_left integral_symBump_le (mul_nonneg h2.le h1)
  nlinarith

-- Weighted Cauchy–Schwarz: `(∫ k g)² ≤ (∫ k)(∫ k g²)` for `k ≥ 0`.
private theorem sq_integral_mul_le {k g : ℝ → ℝ} (hk : ∀ x, 0 ≤ k x) (h1 : Integrable k)
    (h2 : Integrable fun x => k x * g x) (h3 : Integrable fun x => k x * g x ^ 2) :
    (∫ x, k x * g x) ^ 2 ≤ (∫ x, k x) * ∫ x, k x * g x ^ 2 := by
  have key : ∀ t : ℝ, 0 ≤ (∫ x, k x) * (t * t) + (-2 * ∫ x, k x * g x) * t +
      ∫ x, k x * g x ^ 2 := by
    intro t
    have e : (∫ x, k x) * (t * t) + (-2 * ∫ x, k x * g x) * t + ∫ x, k x * g x ^ 2 =
        ∫ x, k x * (g x - t) ^ 2 := by
      have : (fun x => k x * (g x - t) ^ 2) =
          fun x => (k x * g x ^ 2 + (-2 * t) * (k x * g x)) + (t * t) * k x := by
        funext x
        ring
      rw [this, integral_add (f := fun x => k x * g x ^ 2 + -2 * t * (k x * g x))
        (g := fun x => t * t * k x) (h3.add (h2.const_mul _)) (h1.const_mul _),
        integral_add (f := fun x => k x * g x ^ 2) (g := fun x => -2 * t * (k x * g x)) h3
          (h2.const_mul _), integral_const_mul, integral_const_mul]
      ring
    rw [e]
    exact MeasureTheory.integral_nonneg fun x => mul_nonneg (hk x) (sq_nonneg _)
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

/-- **Second moment of the smoothing.** $\int \tilde f^2 \le (T^{\delta} \int \beta)^2
\int f^2$. -/
public theorem integral_scaleSmoothing_sq_le (h : AffineHyp c θ A T S f) (δ : ℝ) :
    ∫ u, scaleSmoothing f T δ u ^ 2 ≤ (T ^ δ * ∫ x, symBump x) ^ 2 * ∫ u, f u ^ 2 := by
  have hT : 0 < T := by linarith [h.one_le]
  set k := affineSmoothKernel T δ
  have hk : Integrable k := integrable_smoothKernel hT δ
  have hk0 : ∀ t, 0 ≤ k t := fun t => symBump_nonneg _
  have hconv := h.integrable_sq.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hk
  have hpt : ∀ u, scaleSmoothing f T δ u ^ 2 ≤ T ^ 2 * (∫ t, k t) *
      convolution (fun x => f x ^ 2) k (ContinuousLinearMap.mul ℝ ℝ) volume u := by
    intro u
    rw [scaleSmoothing_eq_conv, convolution_mul, convolution_mul, mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg T)
    have hku : Integrable fun v => k (u - v) := hk.comp_sub_left u
    have hbd : ∀ v, ‖k (u - v)‖ ≤ 1 := fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hk0 _)]
      exact symBump_le_one _
    have hkm : AEStronglyMeasurable (fun v => k (u - v)) volume := hku.aestronglyMeasurable
    have := sq_integral_mul_le (k := fun v => k (u - v)) (g := f) (fun v => hk0 _) hku
      (h.integrable.bdd_mul hkm (Eventually.of_forall hbd) |>.congr
        (Eventually.of_forall fun v => by simp [mul_comm]))
      (h.integrable_sq.bdd_mul hkm (Eventually.of_forall hbd) |>.congr
        (Eventually.of_forall fun v => by simp [mul_comm]))
    rw [integral_sub_left_eq_self k volume u] at this
    calc (∫ t, f t * k (u - t)) ^ 2 = (∫ v, k (u - v) * f v) ^ 2 := by
          congr 1; exact integral_congr_ae (Eventually.of_forall fun v => by simp [mul_comm])
      _ ≤ (∫ t, k t) * ∫ v, k (u - v) * f v ^ 2 := this
      _ = (∫ t, k t) * ∫ t, f t ^ 2 * k (u - t) := by
          congr 1; exact integral_congr_ae (Eventually.of_forall fun v => by simp [mul_comm])
  calc ∫ u, scaleSmoothing f T δ u ^ 2
      ≤ ∫ u, T ^ 2 * (∫ t, k t) *
          convolution (fun x => f x ^ 2) k (ContinuousLinearMap.mul ℝ ℝ) volume u :=
        integral_mono_of_nonneg (Eventually.of_forall fun u => sq_nonneg _)
          (hconv.const_mul _) (Eventually.of_forall hpt)
    _ = T ^ 2 * (∫ t, k t) * ((∫ u, f u ^ 2) * ∫ t, k t) := by
        rw [integral_const_mul, integral_convolution _ h.integrable_sq hk]
        rfl
    _ = (T ^ δ * ∫ x, symBump x) ^ 2 * ∫ u, f u ^ 2 := by
        rw [integral_smoothKernel hT δ]
        field_simp

/-- **Second moment bound for the smoothing.** $\int \tilde f^2 \le 16 T^{2\delta} \int f^2$. -/
public theorem integral_scaleSmoothing_sq_le_sixteen_mul (h : AffineHyp c θ A T S f) (δ : ℝ) :
    ∫ u, scaleSmoothing f T δ u ^ 2 ≤ 16 * (T ^ δ) ^ 2 * ∫ u, f u ^ 2 := by
  have hT : 0 < T := by linarith [h.one_le]
  refine (h.integral_scaleSmoothing_sq_le δ).trans ?_
  have hf2 : 0 ≤ ∫ u, f u ^ 2 := MeasureTheory.integral_nonneg fun u => sq_nonneg _
  have hTd := Real.rpow_pos_of_pos hT δ
  have : (T ^ δ * ∫ x, symBump x) ^ 2 ≤ 16 * (T ^ δ) ^ 2 := by
    rw [mul_pow]
    have h1 : (∫ x, symBump x) ^ 2 ≤ 16 := by
      nlinarith [integral_symBump_le, integral_symBump_nonneg]
    nlinarith [sq_nonneg (T ^ δ)]
  exact mul_le_mul_of_nonneg_right this hf2

/-- **Local lower bound for the smoothing.**
$\tilde f(u) \ge T \int_{u - T^{\delta - 1}}^{u + T^{\delta - 1}} f$. -/
public theorem le_scaleSmoothing (h : AffineHyp c θ A T S f) (δ u : ℝ) :
    T * ∫ v in Set.Icc (u - T ^ (δ - 1)) (u + T ^ (δ - 1)), f v ≤ scaleSmoothing f T δ u := by
  have hT : 0 < T := by linarith [h.one_le]
  unfold scaleSmoothing
  refine mul_le_mul_of_nonneg_left ?_ hT.le
  have hTd : 0 < T ^ δ := Real.rpow_pos_of_pos hT δ
  have e : T ^ (δ - 1) = T ^ δ / T := Real.rpow_sub_one hT.ne' δ
  calc ∫ v in Set.Icc (u - T ^ (δ - 1)) (u + T ^ (δ - 1)), f v
      = ∫ v in Set.Icc (u - T ^ (δ - 1)) (u + T ^ (δ - 1)),
          symBump (T * (u - v) / T ^ δ) * f v := by
        refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
        rw [symBump_eq_one, one_mul]
        rw [abs_div, abs_mul, abs_of_pos hT, abs_of_pos hTd, div_le_one hTd]
        have : |u - v| ≤ T ^ δ / T := by
          rw [← e]
          exact abs_le.mpr ⟨by linarith [hv.2], by linarith [hv.1]⟩
        calc T * |u - v| ≤ T * (T ^ δ / T) := mul_le_mul_of_nonneg_left this hT.le
          _ = T ^ δ := by field_simp
    _ ≤ ∫ v, symBump (T * (u - v) / T ^ δ) * f v :=
        setIntegral_le_integral (h.integrable_kernel_mul δ u)
          (Eventually.of_forall fun v => mul_nonneg (symBump_nonneg _) (h.nonneg v))

/-- **Monotonicity of the smoothing in the width.** If $\delta_1 \le \delta$ then
$\tilde f_{\delta_1} \le \tilde f_{\delta}$ pointwise. -/
public theorem scaleSmoothing_mono (h : AffineHyp c θ A T S f) {δ₁ δ : ℝ} (hδ : δ₁ ≤ δ)
    (u : ℝ) : scaleSmoothing f T δ₁ u ≤ scaleSmoothing f T δ u := by
  have hT : 0 < T := by linarith [h.one_le]
  unfold scaleSmoothing
  refine mul_le_mul_of_nonneg_left (integral_mono (h.integrable_kernel_mul δ₁ u)
    (h.integrable_kernel_mul δ u) fun v => ?_) hT.le
  refine mul_le_mul_of_nonneg_right (symBump_anti ?_) (h.nonneg v)
  have h1 : 0 < T ^ δ₁ := Real.rpow_pos_of_pos hT δ₁
  have h2 : T ^ δ₁ ≤ T ^ δ := Real.rpow_le_rpow_of_exponent_le h.one_le hδ
  rw [abs_div, abs_div, abs_of_pos h1, abs_of_pos (h1.trans_le h2)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) h1 h2

/-- **Fourier transform of the smoothing.**
$|\hat{\tilde f}(\xi)| = T^{\delta} |\hat\beta(T^{\delta}\xi/T)|\, |\hat f(\xi)|$. -/
public theorem norm_fourier_scaleSmoothing (h : AffineHyp c θ A T S f) (δ ξ : ℝ) :
    ‖𝓕 (fun u : ℝ => (scaleSmoothing f T δ u : ℂ)) ξ‖ =
      T ^ δ * ‖𝓕 (fun x : ℝ => (symBump x : ℂ)) (T ^ δ * ξ / T)‖ *
        ‖𝓕 (fun u : ℝ => (f u : ℂ)) ξ‖ := by
  have hT : 0 < T := by linarith [h.one_le]
  have hTd : 0 < T ^ δ := Real.rpow_pos_of_pos hT δ
  set kc : ℝ → ℂ := fun t => (affineSmoothKernel T δ t : ℂ)
  set fc : ℝ → ℂ := fun u => (f u : ℂ)
  have hkc : Integrable kc := (integrable_smoothKernel hT δ).ofReal
  have e1 : (fun u : ℝ => (scaleSmoothing f T δ u : ℂ)) =
      fun u => (T : ℂ) * (fc ⋆[ContinuousLinearMap.mul ℂ ℂ] kc) u := by
    funext u
    rw [scaleSmoothing_eq_conv, convolution_mul, convolution_mul]
    push_cast
    rw [← integral_complex_ofReal]
    push_cast
    rfl
  have e2 : 𝓕 (fun u : ℝ => (T : ℂ) * (fc ⋆[ContinuousLinearMap.mul ℂ ℂ] kc) u) ξ =
      (T : ℂ) * 𝓕 (fc ⋆[ContinuousLinearMap.mul ℂ ℂ] kc) ξ := by
    rw [Real.fourier_real_eq, Real.fourier_real_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  have e3 : 𝓕 kc ξ = ((T ^ δ / T : ℝ) : ℂ) *
      𝓕 (fun x : ℝ => (symBump x : ℂ)) (T ^ δ * ξ / T) := by
    rw [Real.fourier_real_eq, Real.fourier_real_eq]
    obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ,
        G = fun s : ℝ => 𝐞 (-(s * (T ^ δ * ξ / T))) • (symBump s : ℂ) := ⟨_, rfl⟩
    have : (fun v : ℝ => 𝐞 (-(v * ξ)) • kc v) = fun v => G ((T / T ^ δ) * v) := by
      funext v
      simp only [kc, affineSmoothKernel, hG]
      congr 3
      · field_simp
      · ring_nf
    rw [this, Measure.integral_comp_mul_left G, inv_div, abs_of_pos (div_pos hTd hT),
      Complex.real_smul, hG]
  rw [e1, e2, Real.fourier_mul_convolution_eq h.integrable_ofReal hkc, e3, norm_mul, norm_mul,
    norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hT, abs_of_pos (div_pos hTd hT)]
  field_simp
  ring

end AffineHyp

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
