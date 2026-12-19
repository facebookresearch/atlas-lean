/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary integrals against the standard Gaussian measure

This file collects the explicit integrals against the standard Gaussian measure
`stdGaussian E` of a finite-dimensional real inner product space `E` that the proof of the
`ℓ`-position theorem uses:

* the integrals of `cos ⟪x, t⟫` and `sin ⟪x, t⟫` and of their products;
* the integrals of `cos ⟪x, t⟫ ⟪x, e⟫` and `sin ⟪x, t⟫ ⟪x, e⟫`;
* the invariance of `stdGaussian E` under `x ↦ -x` and under the "rotations"
  `(x, y) ↦ ρ x + σ y` with `ρ² + σ² = 1`.

## References

* G. Pisier, *The volume of convex bodies and Banach space geometry*, Cambridge University Press,
  1989 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian integrability of bounded continuous functions.** Let $E$ be a finite-dimensional real
inner product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure on
$E$ (the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where
$n = \dim E$, with respect to the Lebesgue measure that gives the unit cube of an orthonormal basis
volume $1$). Let $F$ be a normed abelian group and $f : E \to F$ a continuous function with
$\lVert f(x)\rVert \le C$ for every $x \in E$, for some real $C$. Then $f$ is integrable with
respect to $\gamma$. -/
theorem _root_.ProbabilityTheory.integrable_stdGaussian_of_bounded {F : Type*}
    [NormedAddCommGroup F] {f : E → F} (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable f (stdGaussian E) :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)

/-- **Gaussian integrability of the norm.** Let $E$ be a finite-dimensional real inner product space
with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure on $E$ (the probability
measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with respect to
the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$). Then
$x \mapsto \lVert x\rVert$ is integrable with respect to $\gamma$. -/
theorem integrable_norm_stdGaussian : Integrable (fun x : E ↦ ‖x‖) (stdGaussian E) :=
  ((IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable one_le_two).norm

/-- **Gaussian integrability of the squared norm.** Let $E$ be a finite-dimensional real inner
product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure on $E$ (the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with
respect to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$). Then
$x \mapsto \lVert x\rVert^2$ is integrable with respect to $\gamma$. -/
theorem integrable_norm_sq_stdGaussian :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) (stdGaussian E) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable_norm_pow two_ne_zero

/-- **Gaussian integrability of the square of a linear functional.** Let $E$ be a finite-dimensional
real inner product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure
on $E$ (the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where
$n = \dim E$, with respect to the Lebesgue measure that gives the unit cube of an orthonormal basis
volume $1$). For every $u \in E$, the function $x \mapsto \langle u, x\rangle^2$ is integrable with
respect to $\gamma$. -/
theorem integrable_inner_sq_stdGaussian (u : E) :
    Integrable (fun x : E ↦ ⟪u, x⟫ ^ 2) (stdGaussian E) :=
  (integrable_norm_sq_stdGaussian.const_mul (‖u‖ ^ 2)).mono'
    (by fun_prop : Continuous fun x : E ↦ ⟪u, x⟫ ^ 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc ⟪u, x⟫ ^ 2 = |⟪u, x⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (‖u‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u x) 2
        _ = ‖u‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ _)

/-- **Gaussian second moment of a linear functional.** Let $E$ be a finite-dimensional real inner
product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure on $E$ (the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with
respect to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$). For
every $u \in E$, $\int_E \langle u, x\rangle^2 \, d\gamma(x) = \lVert u\rVert^2$. -/
theorem integral_inner_sq_stdGaussian (u : E) :
    ∫ x, ⟪u, x⟫ ^ 2 ∂(stdGaussian E) = ‖u‖ ^ 2 := by
  have h := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id u u
  rw [covarianceBilin_stdGaussian] at h
  have h0 : (stdGaussian E)[id] = 0 := by simp
  simp only [h0, sub_zero] at h
  rw [← real_inner_self_eq_norm_sq]
  simp only [sq]
  rw [← h]
  rfl

/-- **Characteristic function of the standard Gaussian.** Let $E$ be a finite-dimensional real inner
product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure on $E$ (the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with
respect to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$). For
every $t \in E$, $\int_E e^{i\langle x, t\rangle} \, d\gamma(x) = e^{-\lVert t\rVert^2/2}$. -/
theorem integral_cexp_inner_stdGaussian (t : E) :
    ∫ x, cexp (⟪x, t⟫ * I) ∂(stdGaussian E) = cexp (-(‖t‖ ^ 2 / 2 : ℝ)) := by
  rw [← charFun_apply, charFun_stdGaussian]
  congr 1
  push_cast
  ring

/-- **Gaussian integrability of the exponential $e^{i\langle x, t\rangle}$.** Let $E$ be a
finite-dimensional real inner product space with its Borel $\sigma$-algebra and $\gamma$ the
standard Gaussian measure on $E$ (the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with respect to the Lebesgue measure
that gives the unit cube of an orthonormal basis volume $1$). For every $t \in E$, the
complex-valued function $x \mapsto e^{i\langle x, t\rangle}$ is integrable with respect to $\gamma$.
-/
theorem integrable_cexp_inner_stdGaussian (t : E) :
    Integrable (fun x : E ↦ cexp (⟪x, t⟫ * I)) (stdGaussian E) :=
  integrable_stdGaussian_of_bounded (by fun_prop) 1 fun x ↦ by
    rw [Complex.norm_exp_ofReal_mul_I]

/-- **Gaussian integral of the cosine of a linear functional.** Let $E$ be a finite-dimensional real
inner product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure on
$E$ (the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where
$n = \dim E$, with respect to the Lebesgue measure that gives the unit cube of an orthonormal basis
volume $1$). For every $t \in E$, $\int_E \cos\langle x, t\rangle \, d\gamma(x) = e^{-\lVert
t\rVert^2/2}$. -/
theorem integral_cos_inner_stdGaussian (t : E) :
    ∫ x, Real.cos ⟪x, t⟫ ∂(stdGaussian E) = Real.exp (-(‖t‖ ^ 2 / 2)) := by
  have h := congrArg Complex.re (integral_cexp_inner_stdGaussian (E := E) t)
  rw [← RCLike.re_to_complex, ← integral_re (integrable_cexp_inner_stdGaussian t)] at h
  simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at h
  rw [h, ← Complex.ofReal_neg, Complex.exp_ofReal_re]

/-- **Gaussian integral of the sine of a linear functional.** Let $E$ be a finite-dimensional real
inner product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure on
$E$ (the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where
$n = \dim E$, with respect to the Lebesgue measure that gives the unit cube of an orthonormal basis
volume $1$). For every $t \in E$, $\int_E \sin\langle x, t\rangle \, d\gamma(x) = 0$. -/
theorem integral_sin_inner_stdGaussian (t : E) :
    ∫ x, Real.sin ⟪x, t⟫ ∂(stdGaussian E) = 0 := by
  have h := congrArg Complex.im (integral_cexp_inner_stdGaussian (E := E) t)
  rw [← RCLike.im_to_complex, ← integral_im (integrable_cexp_inner_stdGaussian t)] at h
  simp only [RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im] at h
  rw [h, ← Complex.ofReal_neg, Complex.exp_ofReal_im]

/-- **Gaussian integrability of the cosine of a linear functional.** Let $E$ be a finite-dimensional
real inner product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure
on $E$ (the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where
$n = \dim E$, with respect to the Lebesgue measure that gives the unit cube of an orthonormal basis
volume $1$). For every $t \in E$, the function $x \mapsto \cos\langle x, t\rangle$ is integrable
with respect to $\gamma$. -/
theorem integrable_cos_inner_stdGaussian (t : E) :
    Integrable (fun x : E ↦ Real.cos ⟪x, t⟫) (stdGaussian E) :=
  integrable_stdGaussian_of_bounded (by fun_prop) 1 fun x ↦ by
    simpa using Real.abs_cos_le_one _

/-- **Gaussian integrability of the sine of a linear functional.** Let $E$ be a finite-dimensional
real inner product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure
on $E$ (the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where
$n = \dim E$, with respect to the Lebesgue measure that gives the unit cube of an orthonormal basis
volume $1$). For every $t \in E$, the function $x \mapsto \sin\langle x, t\rangle$ is integrable
with respect to $\gamma$. -/
theorem integrable_sin_inner_stdGaussian (t : E) :
    Integrable (fun x : E ↦ Real.sin ⟪x, t⟫) (stdGaussian E) :=
  integrable_stdGaussian_of_bounded (by fun_prop) 1 fun x ↦ by
    simpa using Real.abs_sin_le_one _

/-- **Symmetry of the standard Gaussian.** Let $E$ be a finite-dimensional real inner product space
with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure on $E$ (the probability
measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with respect to
the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$). For every
function $f$ from $E$ to a real normed vector space,
$\int_E f(-x) \, d\gamma(x) = \int_E f(x) \, d\gamma(x)$. The integrals are Bochner integrals, which
are $0$ for a non-integrable function (and for every function when the target space is not
complete), and the identity holds in all cases. -/
theorem integral_comp_neg_stdGaussian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) : ∫ x, f (-x) ∂(stdGaussian E) = ∫ x, f x ∂(stdGaussian E) := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hmap : (stdGaussian E).map e = stdGaussian E := stdGaussian_map e
  have hmp : MeasurePreserving e (stdGaussian E) (stdGaussian E) :=
    ⟨e.continuous.measurable, hmap⟩
  exact hmp.integral_comp e.toHomeomorph.measurableEmbedding f

/-- **Gaussian integral of an odd function.** Let $E$ be a finite-dimensional real inner product
space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure on $E$ (the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with
respect to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$). If
$f : E \to \mathbb{R}$ is odd, that is, $f(-x) = -f(x)$ for every $x$, then
$\int_E f \, d\gamma = 0$. The integral is a Bochner integral, so this also holds, trivially, when
$f$ is not integrable. -/
theorem integral_eq_zero_of_odd {f : E → ℝ} (hf : ∀ x, f (-x) = -f x) :
    ∫ x, f x ∂(stdGaussian E) = 0 := by
  have h := integral_comp_neg_stdGaussian (E := E) f
  simp only [hf, integral_neg] at h
  linarith

/-- **Gaussian integral of a cosine times a linear functional.** Let $E$ be a finite-dimensional
real inner product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure
on $E$ (the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where
$n = \dim E$, with respect to the Lebesgue measure that gives the unit cube of an orthonormal basis
volume $1$). For all $t, e \in E$, $\int_E \cos\langle x, t\rangle \, \langle x, e\rangle \,
d\gamma(x) = 0$. -/
theorem integral_cos_inner_mul_inner_stdGaussian (t e : E) :
    ∫ x, Real.cos ⟪x, t⟫ * ⟪x, e⟫ ∂(stdGaussian E) = 0 :=
  integral_eq_zero_of_odd fun x ↦ by simp [inner_neg_left]

/-- **Gaussian integral of a sine times a linear functional.** Let $E$ be a finite-dimensional real
inner product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure on
$E$ (the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where
$n = \dim E$, with respect to the Lebesgue measure that gives the unit cube of an orthonormal basis
volume $1$). For all $t, e \in E$, $\int_E \sin\langle x, t\rangle \, \langle x, e\rangle \,
d\gamma(x) = \langle t, e\rangle \, e^{-\lVert t\rVert^2/2}$. -/
theorem integral_sin_inner_mul_inner_stdGaussian (t e : E) :
    ∫ x, Real.sin ⟪x, t⟫ * ⟪x, e⟫ ∂(stdGaussian E) =
      ⟪t, e⟫ * Real.exp (-(‖t‖ ^ 2 / 2)) := by
  have hform : ∀ (x : E) (τ : ℝ), ⟪x, t + τ • e⟫ = ⟪x, t⟫ + τ * ⟪x, e⟫ := fun x τ ↦ by
    rw [inner_add_right, real_inner_smul_right]
  have hdiff : ∀ (x : E) (τ : ℝ), HasDerivAt (fun τ : ℝ ↦ Real.cos ⟪x, t + τ • e⟫)
      (-(Real.sin ⟪x, t + τ • e⟫ * ⟪x, e⟫)) τ := fun x τ ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ ⟪x, t⟫ + τ * ⟪x, e⟫) (1 * ⟪x, e⟫) τ :=
      ((hasDerivAt_id τ).mul_const ⟪x, e⟫).const_add ⟪x, t⟫
    have h2 := h1.cos
    simp only [one_mul] at h2
    convert h2 using 1
    · funext τ; rw [hform]
    · rw [hform]; ring
  have hInt := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussian E)
    (x₀ := (0 : ℝ)) (s := Set.univ) (F := fun τ x ↦ Real.cos ⟪x, t + τ • e⟫)
    (F' := fun τ x ↦ -(Real.sin ⟪x, t + τ • e⟫ * ⟪x, e⟫)) (bound := fun x ↦ ‖x‖ * ‖e‖)
    Filter.univ_mem (Filter.Eventually.of_forall fun τ ↦ (by fun_prop : Continuous
      fun x : E ↦ Real.cos ⟪x, t + τ • e⟫).aestronglyMeasurable)
    (integrable_cos_inner_stdGaussian _) (by fun_prop : Continuous
      fun x : E ↦ -(Real.sin ⟪x, t + (0 : ℝ) • e⟫ * ⟪x, e⟫)).aestronglyMeasurable
    (ae_of_all _ fun x τ _ ↦ by
      rw [norm_neg, norm_mul]
      calc ‖Real.sin ⟪x, t + τ • e⟫‖ * ‖⟪x, e⟫‖ ≤ 1 * (‖x‖ * ‖e‖) := by
            gcongr
            · simpa using Real.abs_sin_le_one _
            · exact norm_inner_le_norm x e
        _ = ‖x‖ * ‖e‖ := one_mul _)
    (integrable_norm_stdGaussian.mul_const _) (ae_of_all _ fun x τ _ ↦ hdiff x τ)
  have hL := hInt.2
  have hfun : (fun τ : ℝ ↦ ∫ x, Real.cos ⟪x, t + τ • e⟫ ∂(stdGaussian E)) =
      fun τ ↦ Real.exp (-((‖t‖ ^ 2 + 2 * τ * ⟪t, e⟫ + τ ^ 2 * ‖e‖ ^ 2) / 2)) := by
    funext τ
    rw [integral_cos_inner_stdGaussian, norm_add_sq_real, norm_smul, real_inner_smul_right,
      mul_pow, Real.norm_eq_abs, sq_abs]
    ring_nf
  rw [hfun] at hL
  have hp : HasDerivAt (fun τ : ℝ ↦ -((‖t‖ ^ 2 + 2 * τ * ⟪t, e⟫ + τ ^ 2 * ‖e‖ ^ 2) / 2))
      (-⟪t, e⟫) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪t, e⟫)
    have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖e‖ ^ 2)
    have h3 := (((h1.add h2).const_add (‖t‖ ^ 2)).div_const 2).neg
    convert h3 using 1
    · funext τ; simp only [id, Pi.neg_apply, Pi.add_apply]; ring
    · norm_num
  have huniq := hL.unique hp.exp
  simp only [zero_smul, add_zero, integral_neg] at huniq
  have hval : Real.exp (-((‖t‖ ^ 2 + 2 * 0 * ⟪t, e⟫ + 0 ^ 2 * ‖e‖ ^ 2) / 2)) =
      Real.exp (-(‖t‖ ^ 2 / 2)) := by norm_num
  rw [hval] at huniq
  linear_combination -huniq

/-- **Gaussian integral of a product of two cosines.** Let $E$ be a finite-dimensional real inner
product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure on $E$ (the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with
respect to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$). For
all $s, t \in E$, $\int_E \cos\langle x, s\rangle \cos\langle x, t\rangle \, d\gamma(x) =
e^{-(\lVert s\rVert^2 + \lVert t\rVert^2)/2} \cosh\langle s, t\rangle$. -/
theorem integral_cos_mul_cos_stdGaussian (s t : E) :
    ∫ x, Real.cos ⟪x, s⟫ * Real.cos ⟪x, t⟫ ∂(stdGaussian E) =
      Real.exp (-((‖s‖ ^ 2 + ‖t‖ ^ 2) / 2)) * Real.cosh ⟪s, t⟫ := by
  have h : ∀ x : E, Real.cos ⟪x, s⟫ * Real.cos ⟪x, t⟫ =
      (Real.cos ⟪x, s - t⟫ + Real.cos ⟪x, s + t⟫) / 2 := fun x ↦ by
    rw [inner_sub_right, inner_add_right, Real.cos_sub, Real.cos_add]; ring
  simp_rw [h]
  rw [integral_div, integral_add (integrable_cos_inner_stdGaussian _)
    (integrable_cos_inner_stdGaussian _), integral_cos_inner_stdGaussian,
    integral_cos_inner_stdGaussian, norm_sub_sq_real, norm_add_sq_real, Real.cosh_eq,
    mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; congr 1 <;> congr 1 <;> ring

/-- **Gaussian integral of a product of two sines.** Let $E$ be a finite-dimensional real inner
product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure on $E$ (the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with
respect to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$). For
all $s, t \in E$, $\int_E \sin\langle x, s\rangle \sin\langle x, t\rangle \, d\gamma(x) =
e^{-(\lVert s\rVert^2 + \lVert t\rVert^2)/2} \sinh\langle s, t\rangle$. -/
theorem integral_sin_mul_sin_stdGaussian (s t : E) :
    ∫ x, Real.sin ⟪x, s⟫ * Real.sin ⟪x, t⟫ ∂(stdGaussian E) =
      Real.exp (-((‖s‖ ^ 2 + ‖t‖ ^ 2) / 2)) * Real.sinh ⟪s, t⟫ := by
  have h : ∀ x : E, Real.sin ⟪x, s⟫ * Real.sin ⟪x, t⟫ =
      (Real.cos ⟪x, s - t⟫ - Real.cos ⟪x, s + t⟫) / 2 := fun x ↦ by
    rw [inner_sub_right, inner_add_right, Real.cos_sub, Real.cos_add]; ring
  simp_rw [h]
  rw [integral_div, integral_sub (integrable_cos_inner_stdGaussian _)
    (integrable_cos_inner_stdGaussian _), integral_cos_inner_stdGaussian,
    integral_cos_inner_stdGaussian, norm_sub_sq_real, norm_add_sq_real, Real.sinh_eq,
    mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add]
  congr 1; congr 1 <;> congr 1 <;> ring

/-- **Gaussian integral of a cosine times a sine.** Let $E$ be a finite-dimensional real inner
product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure on $E$ (the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with
respect to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$). For
all $s, t \in E$, $\int_E \cos\langle x, s\rangle \sin\langle x, t\rangle \, d\gamma(x) = 0$. -/
theorem integral_cos_mul_sin_stdGaussian (s t : E) :
    ∫ x, Real.cos ⟪x, s⟫ * Real.sin ⟪x, t⟫ ∂(stdGaussian E) = 0 :=
  integral_eq_zero_of_odd fun x ↦ by simp [inner_neg_left]

/-- **Gaussian integral of a sine times a cosine.** Let $E$ be a finite-dimensional real inner
product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure on $E$ (the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with
respect to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$). For
all $s, t \in E$, $\int_E \sin\langle x, s\rangle \cos\langle x, t\rangle \, d\gamma(x) = 0$. -/
theorem integral_sin_mul_cos_stdGaussian (s t : E) :
    ∫ x, Real.sin ⟪x, s⟫ * Real.cos ⟪x, t⟫ ∂(stdGaussian E) = 0 :=
  integral_eq_zero_of_odd fun x ↦ by simp [inner_neg_left]

/-- **Rotation invariance of the standard Gaussian.** Let $E$ be a finite-dimensional real inner
product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure on $E$ (the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with
respect to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$). If
$\rho, \sigma$ are real numbers with $\rho^2 + \sigma^2 = 1$, then the image of the product measure
$\gamma \otimes \gamma$ on $E \times E$ under $(x, y) \mapsto \rho x + \sigma y$ is $\gamma$. -/
theorem map_rotation_stdGaussian {ρ σ : ℝ} (h : ρ ^ 2 + σ ^ 2 = 1) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p : E × E ↦ ρ • p.1 + σ • p.2) =
      stdGaussian E := by
  have hmeas : Measurable fun p : E × E ↦ ρ • p.1 + σ • p.2 := by fun_prop
  have : IsProbabilityMeasure
      (((stdGaussian E).prod (stdGaussian E)).map (fun p : E × E ↦ ρ • p.1 + σ • p.2)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, charFun_apply, integral_map hmeas.aemeasurable
    (by fun_prop : Continuous fun x : E ↦ cexp (⟪x, t⟫ * I)).aestronglyMeasurable,
    integral_cexp_inner_stdGaussian]
  have hsplit : ∀ p : E × E, cexp (⟪ρ • p.1 + σ • p.2, t⟫ * I) =
      cexp (⟪p.1, ρ • t⟫ * I) * cexp (⟪p.2, σ • t⟫ * I) := fun p ↦ by
    rw [← Complex.exp_add, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right]
    push_cast; ring_nf
  simp_rw [hsplit]
  rw [integral_prod_mul (fun x : E ↦ cexp (⟪x, ρ • t⟫ * I)) (fun y : E ↦ cexp (⟪y, σ • t⟫ * I)),
    integral_cexp_inner_stdGaussian, integral_cexp_inner_stdGaussian, ← Complex.exp_add]
  congr 1
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  have hc : (ρ : ℂ) ^ 2 + (σ : ℂ) ^ 2 = 1 := by exact_mod_cast h
  push_cast
  linear_combination (-(‖t‖ : ℂ) ^ 2 / 2) * hc

/-- **Iterated Gaussian integral along a rotation.** Let $E$ be a finite-dimensional real inner
product space with its Borel $\sigma$-algebra and $\gamma$ the standard Gaussian measure on $E$ (the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with
respect to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$). If
$\rho, \sigma$ are real numbers with $\rho^2 + \sigma^2 = 1$ and $f : E \to \mathbb{R}$ is
integrable with respect to $\gamma$, then $\int_E \bigl(\int_E f(\rho x + \sigma y) \,
d\gamma(y)\bigr) \, d\gamma(x) = \int_E f \, d\gamma$. -/
theorem integral_integral_rotation_stdGaussian {ρ σ : ℝ} (h : ρ ^ 2 + σ ^ 2 = 1)
    {f : E → ℝ} (hf : Integrable f (stdGaussian E)) :
    ∫ x, ∫ y, f (ρ • x + σ • y) ∂(stdGaussian E) ∂(stdGaussian E) =
      ∫ x, f x ∂(stdGaussian E) := by
  have hmeas : Measurable fun p : E × E ↦ ρ • p.1 + σ • p.2 := by fun_prop
  have hmap := map_rotation_stdGaussian (E := E) h
  have hf' : Integrable f (((stdGaussian E).prod (stdGaussian E)).map
      (fun p : E × E ↦ ρ • p.1 + σ • p.2)) := by rw [hmap]; exact hf
  have hcomp : Integrable (fun p : E × E ↦ f (ρ • p.1 + σ • p.2))
      ((stdGaussian E).prod (stdGaussian E)) :=
    hf'.comp_measurable hmeas
  rw [← integral_prod _ hcomp]
  conv_rhs => rw [← hmap]
  rw [integral_map hmeas.aemeasurable (by rw [hmap]; exact hf.aestronglyMeasurable)]

/-- **Integrability of a function composed with a Gaussian rotation.** Let $E$ be a
finite-dimensional real inner product space with its Borel $\sigma$-algebra and $\gamma$ the
standard Gaussian measure on $E$ (the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with respect to the Lebesgue measure
that gives the unit cube of an orthonormal basis volume $1$). If $\rho, \sigma$ are real numbers
with $\rho^2 + \sigma^2 = 1$ and $f : E \to \mathbb{R}$ is integrable with respect to $\gamma$, then
$(x, y) \mapsto f(\rho x + \sigma y)$ is integrable on $E \times E$ with respect to the product
measure $\gamma \otimes \gamma$. -/
theorem integrable_rotation_stdGaussian {ρ σ : ℝ} (h : ρ ^ 2 + σ ^ 2 = 1)
    {f : E → ℝ} (hf : Integrable f (stdGaussian E)) :
    Integrable (fun p : E × E ↦ f (ρ • p.1 + σ • p.2))
      ((stdGaussian E).prod (stdGaussian E)) := by
  have hmeas : Measurable fun p : E × E ↦ ρ • p.1 + σ • p.2 := by fun_prop
  have hmap := map_rotation_stdGaussian (E := E) h
  have hf' : Integrable f (((stdGaussian E).prod (stdGaussian E)).map
      (fun p : E × E ↦ ρ • p.1 + σ • p.2)) := by rw [hmap]; exact hf
  exact hf'.comp_measurable hmeas

end MathlibExt.ConvexGeometry
