/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.DiscreteGaussian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Continuous learning with errors

A sample of the continuous learning with errors (CLWE) distribution is a Gaussian point `y` of a
Euclidean space together with the label `z = (γ ⟪y, w⟫ + e) mod 1`, where `w` is a hidden unit
vector, `γ > 0` a scale and `e` an independent one-dimensional Gaussian of width `β > 0`. The
decision problem asks to tell independent samples with one uniformly random hidden direction from
Gaussian points with independent uniform labels in `[0, 1)`. Its discrete counterpart, learning
with errors over `ZMod q`, is in `CSLibExt/Crypto/PublicKey/Assumptions/LWE.lean`.

With `ρ_s(x) = exp(-π ‖x / s‖²)` (`Cslib.Crypto.DiscreteGaussian.gaussianFunction s 0`) and
`ρ = ρ_1`:

## Main definitions

* `gaussian E`: Mathlib's standard Gaussian on a finite-dimensional real inner product space `E`,
  scaled by `1 / √(2π)`: the Gaussian of covariance `I / (2π)`.
* `noise β`: Mathlib's Gaussian on `ℝ` of mean `0` and variance `β² / (2π)`.
* `clweDistribution w β γ`: the law of `(y, (γ ⟪y, w⟫ + e) mod 1)` for independent `y ∼ gaussian E`
  and `e ∼ noise β`, with the label in `[0, 1)`.
* `clweDensity w β γ`: its density with respect to Lebesgue measure on `E × ℝ` when `β > 0`.
* `nullDistribution E`: the law of a Gaussian point with an independent uniform label in `[0, 1)`.
* `uniformSphere E`: the uniform law on the unit sphere of `E`.
* `plantedSamples m β γ` and `nullSamples E m`: the laws of `m` samples that the decision problem
  asks to distinguish; in the first one hidden direction, uniform on the sphere, serves all
  samples.

## Main results

* `gaussian_eq_withDensity` and `noise_eq_withDensity`: `gaussian E` has density `ρ`, and for
  `β > 0`, `noise β` has density `ρ_β / β`, the densities the source gives (§2.1).
* `isProbabilityMeasure_gaussian`, `isProbabilityMeasure_noise`,
  `isProbabilityMeasure_clweDistribution`, `isProbabilityMeasure_nullDistribution` and
  `isProbabilityMeasure_uniformSphere`: these are probability measures (the last when `E` is
  nontrivial).
* `clweDistribution_eq_withDensity`: for `β > 0` the CLWE distribution has density
  `ρ(y) ∑_{k ∈ ℤ} ρ_β(z + k - γ ⟪y, w⟫) / β` at `(y, z)` for `z ∈ [0, 1)`, and `0` elsewhere.
* `map_clweDistribution`: a linear isometry `R` applied to the points sends the CLWE
  distribution with hidden direction `w` to the one with hidden direction `R w`, and
  `map_nullDistribution`: it leaves the null distribution unchanged.
* `plantedSamples_apply`: the planted law is the average over a uniform hidden direction `w` of
  the law of `m` independent CLWE samples with that `w`.

## Implementation notes

The definitions take any finite-dimensional real inner product space `E` with its Lebesgue
measure (`ℝⁿ` is `EuclideanSpace ℝ (Fin n)`), any vector `w` and any reals `β` and `γ`; the
source's setting is a unit vector `w` and `β, γ > 0`, and the results assume only what they need.
Labels are real numbers in `[0, 1)`, written `Int.fract`, following the source's identification
`𝕋 = ℝ/ℤ = [0, 1)` (§2.2), so the distributions are measures on `E × ℝ` that give no mass outside
`E × [0, 1)`. The uniform law on the sphere normalizes Mathlib's
`MeasureTheory.Measure.toSphere` of the Lebesgue measure. The decision problem is recorded by the
two laws it compares; algorithms, their advantage and the polynomial-time reduction from the
worst-case problem are not formalized.

`gaussian` and `noise` are Mathlib's `ProbabilityTheory.stdGaussian` (scaled by `1 / √(2π)`) and
`ProbabilityTheory.gaussianReal`, so Mathlib's Gaussian API applies to them; the source's
densities `ρ` and `ρ_β / β` are the theorems `gaussian_eq_withDensity` and
`noise_eq_withDensity`. For `β = 0` the noise is the Dirac mass at `0` and the CLWE distribution
is the noiseless one of the source's §6; `β < 0` gives the same laws as `|β|`. On `E = {0}` the
unit sphere is empty and `uniformSphere E` is the zero measure. On `ℝⁿ`, `gaussian` is also
Mathlib's `ProbabilityTheory.multivariateGaussian 0 ((2π)⁻¹ • 1)`, the Gaussian of mean `0` and
covariance `Iₙ / (2π)`, and `MetaMathlibExt.stdGaussian_eq_withDensity` gives the density of
`stdGaussian` there. `uniformSphere E` normalizes the sphere measure as
`MathlibExt.Probability.FiniteKernelLearner.sphereLaw n` does on the unit sphere of `ℝⁿ`, and the
mass it gives a measurable set `D` is the normalized solid angle `MathlibExt.solidAngle D`; the
tests prove both identities.

## References

* [J. Bruna, O. Regev, M. J. Song and Y. Tang, *Continuous LWE* (§2.1, §2.2, §2.3, §6,
  Definitions 2.18 and 2.20, Claim 2.22)][bruna2020continuous]
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Cslib.Crypto.DiscreteGaussian Set
open scoped ENNReal RealInnerProductSpace

namespace Cslib.MachineLearning.ContinuousLWE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `ρ_s(· - c)` is continuous. -/
private theorem continuous_gaussianFunction {F : Type*} [NormedAddCommGroup F] (s : ℝ) (c : F) :
    Continuous (gaussianFunction s c) := by
  unfold gaussianFunction
  fun_prop

/-- A lower integral over `ℝ` is the integral over `[0, 1)` of the sum of the integer
translates. -/
private theorem lintegral_eq_setLIntegral_tsum {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ z in Ico (0 : ℝ) 1, ∑' k : ℤ, F (z + k) := by
  have hcover : (⋃ k : ℤ, Ico (k : ℝ) (k + 1)) = univ := iUnion_Ico_intCast ℝ
  calc ∫⁻ x, F x = ∫⁻ x in ⋃ k : ℤ, Ico (k : ℝ) (k + 1), F x := by
        rw [hcover, Measure.restrict_univ]
    _ = ∑' k : ℤ, ∫⁻ x in Ico (k : ℝ) (k + 1), F x :=
        lintegral_iUnion (fun _ => measurableSet_Ico) (pairwise_disjoint_Ico_intCast ℝ) F
    _ = ∑' k : ℤ, ∫⁻ z in Ico (0 : ℝ) 1, F (z + k) := by
        congr 1
        funext k
        rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
          ← lintegral_add_right_eq_self _ (k : ℝ)]
        congr 1
        funext z
        simp only [indicator, mem_Ico]
        congr 1
        apply propext
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    _ = ∫⁻ z in Ico (0 : ℝ) 1, ∑' k : ℤ, F (z + k) := by
        rw [lintegral_tsum]
        intro k
        exact (hF.comp (measurable_id.add_const _)).aemeasurable

variable (E) in
/-- **Gaussian distribution of covariance $I / (2\pi)$.** Let $E$ be a finite-dimensional real
inner product space, for example $\mathbb{R}^n$. The Gaussian distribution $D_E$ is the image of
the standard Gaussian measure on $E$, of mean $0$ and covariance the identity, under
$y \mapsto y / \sqrt{2\pi}$: the Gaussian of mean $0$ and covariance $I / (2\pi)$.

Source: introduced here, as the distribution $D_{\mathbb{R}^n}$ of [J. Bruna, O. Regev,
M. J. Song and Y. Tang, *Continuous LWE* (§2.1)][bruna2020continuous], which is defined there on
$\mathbb{R}^n$ as the Gaussian of mean $0$ and covariance $I_n / (2\pi)$, with density
$\rho(y) = \exp(-\pi \|y\|^2)$. -/
noncomputable def gaussian : Measure E :=
  (ProbabilityTheory.stdGaussian E).map fun y => (Real.sqrt (2 * Real.pi))⁻¹ • y

/-- **One-dimensional Gaussian of width $\beta$.** For a real $\beta$, the distribution
$D_{\mathbb{R}, \beta}$ is the Gaussian measure on $\mathbb{R}$ of mean $0$ and variance
$\beta^2 / (2\pi)$. For $\beta = 0$ the variance is $0$ and it is the Dirac mass at $0$; $\beta$
and $-\beta$ give the same measure.

Source: introduced here, as the distribution $D_{\mathbb{R}, \beta}$ of [J. Bruna, O. Regev,
M. J. Song and Y. Tang, *Continuous LWE* (§2.1)][bruna2020continuous], which is defined there for
$\beta > 0$ as the one-dimensional Gaussian of mean $0$ and variance $\beta^2 / (2\pi)$, the case
$n = 1$, $r = \beta$ of the Gaussian $D_{\mathbb{R}^n, r}$ of mean $0$ and covariance
$r^2 I_n / (2\pi)$; $\beta = 0$ is the noiseless case of [J. Bruna, O. Regev, M. J. Song and
Y. Tang, *Continuous LWE* (§6)][bruna2020continuous]. -/
noncomputable def noise (β : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 (β ^ 2 / (2 * Real.pi)).toNNReal

/-- **CLWE distribution.** Let $E$ be a finite-dimensional real inner product space, let
$w \in E$ and let $\beta, \gamma$ be real. Let $D_E$ be the Gaussian measure on $E$ of mean $0$
and covariance $I / (2\pi)$ and $D_{\mathbb{R}, \beta}$ the Gaussian measure on $\mathbb{R}$ of
mean $0$ and variance $\beta^2 / (2\pi)$. The CLWE distribution $A_{w, \beta, \gamma}$ is the
law of $(y, z)$ with $z = (\gamma \langle y, w \rangle + e) \bmod 1 \in [0, 1)$, where $(y, e)$
has law $D_E \otimes D_{\mathbb{R}, \beta}$: the image of that product measure under
$(y, e) \mapsto (y, (\gamma \langle y, w \rangle + e) \bmod 1)$, a measure on
$E \times \mathbb{R}$ that gives no mass outside $E \times [0, 1)$. For $\beta = 0$, where
$e = 0$, it is the law of $(y, \gamma \langle y, w \rangle \bmod 1)$.

Source: introduced here, as the CLWE distribution of [J. Bruna, O. Regev, M. J. Song and
Y. Tang, *Continuous LWE* (Definition 2.18)][bruna2020continuous], which is defined there on
$\mathbb{R}^n$ for a unit vector $w$ and $\beta, \gamma > 0$; $\beta = 0$ is the noiseless CLWE
distribution of [J. Bruna, O. Regev, M. J. Song and Y. Tang, *Continuous LWE*
(§6)][bruna2020continuous]. -/
noncomputable def clweDistribution (w : E) (β γ : ℝ) : Measure (E × ℝ) :=
  ((gaussian E).prod (noise β)).map fun p => (p.1, Int.fract (γ * ⟪p.1, w⟫ + p.2))

/-- **Density of the CLWE distribution.** Let $E$ be a finite-dimensional real inner product
space, let $w \in E$ and let $\beta, \gamma$ be real. With $\rho(y) = \exp(-\pi \|y\|^2)$ and
$\rho_\beta(x) = \exp(-\pi x^2 / \beta^2)$, the function on $E \times \mathbb{R}$ given by

$$f(y, z) = \rho(y) \sum_{k \in \mathbb{Z}} \frac{\rho_\beta(z + k - \gamma \langle y, w \rangle)}
{\beta}$$

for $z \in [0, 1)$, and $f(y, z) = 0$ otherwise, with values in $[0, \infty]$. For $\beta \le 0$
each term $\rho_\beta(\cdot) / \beta$ is read as $0$ (with $x / 0 = 0$, and negative values replaced
by $0$), so $f = 0$.

Source: introduced here, for the density of the CLWE distribution in [J. Bruna, O. Regev,
M. J. Song and Y. Tang, *Continuous LWE* (Definition 2.18)][bruna2020continuous], which is given
there up to a constant factor on $\mathbb{R}^n$ for a unit vector $w$ and $\beta, \gamma > 0$. -/
noncomputable def clweDensity (w : E) (β γ : ℝ) : E × ℝ → ℝ≥0∞ :=
  (univ ×ˢ Ico (0 : ℝ) 1).indicator fun p => ENNReal.ofReal (gaussianFunction 1 0 p.1) *
    ∑' k : ℤ, ENNReal.ofReal (gaussianFunction β 0 (p.2 + k - γ * ⟪p.1, w⟫) / β)

variable (E) in
/-- **Null distribution of decision CLWE.** Let $E$ be a finite-dimensional real inner product
space with its Lebesgue measure and let $D_E$ be the Gaussian measure on $E$ of mean $0$ and
covariance $I / (2\pi)$. The null distribution is $D_E \otimes U$, where $U$ is the uniform
distribution on $[0, 1)$, the Lebesgue measure restricted to $[0, 1)$.

Source: introduced here, as the distribution $D_{\mathbb{R}^n} \times U$ of [J. Bruna, O. Regev,
M. J. Song and Y. Tang, *Continuous LWE* (Definition 2.20)][bruna2020continuous], which is
defined there on $\mathbb{R}^n$. -/
noncomputable def nullDistribution : Measure (E × ℝ) :=
  (gaussian E).prod (volume.restrict (Ico (0 : ℝ) 1))

variable (E) in
/-- **Uniform distribution on the unit sphere.** Let $E$ be a finite-dimensional real inner
product space with its Lebesgue measure $\lambda$ and let $S = \{w \in E : \|w\| = 1\}$ be its
unit sphere. The surface measure $\sigma$ of $S$ gives a measurable set $A \subseteq S$ the mass
$\dim E \cdot \lambda(\{t a : a \in A, 0 < t < 1\})$. The uniform distribution on $S$ is the
measure $\sigma / \sigma(S)$, viewed as a measure on $E$. When $E = \{0\}$ the sphere is empty and
$\sigma / \sigma(S) = 0 / 0$ is read as the zero measure.

Source: introduced here, for the random hidden direction of [J. Bruna, O. Regev, M. J. Song and
Y. Tang, *Continuous LWE* (Definition 2.20)][bruna2020continuous], which is uniform on the unit
sphere of $\mathbb{R}^n$ there. -/
noncomputable def uniformSphere : Measure E :=
  ((volume : Measure E).toSphere univ)⁻¹ • ((volume : Measure E).toSphere).map Subtype.val

/-- **Planted distribution of decision CLWE.** Let $E$ be a finite-dimensional real inner
product space, let $m \in \mathbb{N}$ and let $\beta, \gamma$ be real. Let $D_E$ be the Gaussian
measure on $E$ of mean $0$ and covariance $I / (2\pi)$, $D_{\mathbb{R}, \beta}$ the Gaussian
measure on $\mathbb{R}$ of mean $0$ and variance $\beta^2 / (2\pi)$, and $\sigma$ the uniform
distribution on the unit sphere of $E$. The planted distribution is the law of the $m$ samples
$(y_i, (\gamma \langle y_i, w \rangle + e_i) \bmod 1)$, $i < m$, where $w$ has law $\sigma$ and is
the same for all samples, and the pairs $(y_i, e_i)$ have law $D_E \otimes D_{\mathbb{R}, \beta}$,
independently of each other and of $w$. When $E = \{0\}$, where $\sigma$ is the zero measure, it
is the zero measure.

Source: introduced here, as the first distribution of the decision problem
$\mathrm{CLWE}_{\beta, \gamma}$ of [J. Bruna, O. Regev, M. J. Song and Y. Tang, *Continuous LWE*
(Definition 2.20)][bruna2020continuous], which is defined there on $\mathbb{R}^n$ for
$\beta, \gamma > 0$. -/
noncomputable def plantedSamples (m : ℕ) (β γ : ℝ) : Measure (Fin m → E × ℝ) :=
  ((uniformSphere E).prod (Measure.pi fun _ : Fin m => (gaussian E).prod (noise β))).map
    fun p i => ((p.2 i).1, Int.fract (γ * ⟪(p.2 i).1, p.1⟫ + (p.2 i).2))

variable (E) in
/-- **Null samples of decision CLWE.** Let $E$ be a finite-dimensional real inner product space
and let $m \in \mathbb{N}$. With $D_E$ the Gaussian measure on $E$ of mean $0$ and covariance
$I / (2\pi)$ and $U$ the uniform distribution on $[0, 1)$, the null samples are $m$ independent
samples of $D_E \otimes U$: the law $(D_E \otimes U)^{\otimes m}$.

Source: introduced here, as the second distribution of the decision problem
$\mathrm{CLWE}_{\beta, \gamma}$ of [J. Bruna, O. Regev, M. J. Song and Y. Tang, *Continuous LWE*
(Definition 2.20)][bruna2020continuous], which is defined there on $\mathbb{R}^n$. -/
noncomputable def nullSamples (m : ℕ) : Measure (Fin m → E × ℝ) :=
  Measure.pi fun _ : Fin m => nullDistribution E

/-- **The Gaussian has density $\rho$.** Let $E$ be a finite-dimensional real inner product space
with its Lebesgue measure. The Gaussian distribution $D_E$, the image of the standard Gaussian
measure on $E$ under $y \mapsto y / \sqrt{2\pi}$, has the density $\rho(y) = \exp(-\pi \|y\|^2)$
with respect to the Lebesgue measure.

Source: derived here, for the distribution $D_{\mathbb{R}^n}$ of [J. Bruna, O. Regev,
M. J. Song and Y. Tang, *Continuous LWE* (§2.1)][bruna2020continuous], where it is noted that
this is its density. -/
theorem gaussian_eq_withDensity :
    gaussian E = volume.withDensity fun y => ENNReal.ofReal (gaussianFunction 1 0 y) := by
  have hmeas : Measurable fun y : E => ENNReal.ofReal (gaussianFunction 1 0 y) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussianFunction 1 0).measurable
  have hdens : IsProbabilityMeasure
      ((volume : Measure E).withDensity fun y => ENNReal.ofReal (gaussianFunction 1 0 y)) := by
    constructor
    have hint : ∫ y : E, Real.exp (-Real.pi * ‖y‖ ^ 2) = 1 := by
      rw [GaussianFourier.integral_rexp_neg_mul_sq_norm Real.pi_pos, div_self Real.pi_ne_zero,
        Real.one_rpow]
    have hi : Integrable (fun y : E => Real.exp (-Real.pi * ‖y‖ ^ 2)) :=
      .of_integral_ne_zero (by rw [hint]; exact one_ne_zero)
    have hfun : ∀ y : E, gaussianFunction 1 0 y = Real.exp (-Real.pi * ‖y‖ ^ 2) := fun y => by
      simp [gaussianFunction]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [hfun]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), hint, ENNReal.ofReal_one]
  have hmap : IsProbabilityMeasure ((ProbabilityTheory.stdGaussian E).map
      fun y => (Real.sqrt (2 * Real.pi))⁻¹ • y) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [gaussian]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_smul, ProbabilityTheory.charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul hmeas (by simp)]
  have hint : ∀ y : E,
      (ENNReal.ofReal (gaussianFunction 1 0 y)).toReal • Complex.exp (⟪y, t⟫ * Complex.I) =
        Complex.exp (-(Real.pi : ℂ) * ‖y‖ ^ 2 + Complex.I * ⟪t, y⟫) := by
    intro y
    rw [gaussianFunction, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul,
      Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm, sub_zero]
    congr 1
    push_cast
    ring
  simp_rw [hint]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by simpa using Real.pi_pos)]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_self hpi, Complex.one_cpow, one_mul]
  congr 1
  have hr : ‖(Real.sqrt (2 * Real.pi))⁻¹ • t‖ ^ 2 = ‖t‖ ^ 2 / (2 * Real.pi) := by
    rw [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by positivity)]
    ring
  have hr' : ((‖(Real.sqrt (2 * Real.pi))⁻¹ • t‖ : ℝ) : ℂ) ^ 2 =
      ((‖t‖ ^ 2 / (2 * Real.pi) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, hr]
  rw [Complex.I_sq, hr']
  push_cast
  field_simp
  ring

/-- **The noise has density $\rho_\beta / \beta$.** Let $\beta > 0$ and
$\rho_\beta(x) = \exp(-\pi x^2 / \beta^2)$. The Gaussian measure $D_{\mathbb{R}, \beta}$ on
$\mathbb{R}$ of mean $0$ and variance $\beta^2 / (2\pi)$ has the density $\rho_\beta(x) / \beta$
with respect to the Lebesgue measure.

Source: derived here, for the distribution $D_{\mathbb{R}, \beta}$ of [J. Bruna, O. Regev,
M. J. Song and Y. Tang, *Continuous LWE* (§2.1)][bruna2020continuous], where it is noted that
$\rho_s(x) / s^n$ is the density of the Gaussian of mean $0$ and covariance $s^2 I_n / (2\pi)$ on
$\mathbb{R}^n$; here $n = 1$ and $s = \beta$. -/
theorem noise_eq_withDensity {β : ℝ} (hβ : 0 < β) :
    noise β = volume.withDensity fun x => ENNReal.ofReal (gaussianFunction β 0 x / β) := by
  have hpos : 0 < β ^ 2 / (2 * Real.pi) := by positivity
  have hv : (β ^ 2 / (2 * Real.pi)).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact hpos
  symm
  rw [noise, ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv,
    ProbabilityTheory.gaussianPDF_def]
  congr 1
  funext x
  congr 1
  rw [ProbabilityTheory.gaussianPDFReal, Real.coe_toNNReal _ hpos.le]
  simp only [gaussianFunction, sub_zero, Real.norm_eq_abs, sq_abs]
  have hs : Real.sqrt (2 * Real.pi * (β ^ 2 / (2 * Real.pi))) = β := by
    rw [show 2 * Real.pi * (β ^ 2 / (2 * Real.pi)) = β ^ 2 by field_simp]
    exact Real.sqrt_sq hβ.le
  rw [hs, div_eq_inv_mul]
  congr 2
  field_simp

/-- **The Gaussian is a probability measure.** Let $E$ be a finite-dimensional real inner product
space. The Gaussian measure on $E$ of mean $0$ and covariance $I / (2\pi)$ has total mass $1$.

Source: derived here, for the distribution $D_{\mathbb{R}^n}$ of [J. Bruna, O. Regev,
M. J. Song and Y. Tang, *Continuous LWE* (§2.1)][bruna2020continuous]. -/
instance isProbabilityMeasure_gaussian : IsProbabilityMeasure (gaussian E) := by
  unfold gaussian
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- **The noise is a probability measure.** For every real $\beta$, the Gaussian measure on
$\mathbb{R}$ of mean $0$ and variance $\beta^2 / (2\pi)$ has total mass $1$.

Source: derived here, for the distribution $D_{\mathbb{R}, \beta}$ of [J. Bruna, O. Regev,
M. J. Song and Y. Tang, *Continuous LWE* (§2.1)][bruna2020continuous]. -/
instance isProbabilityMeasure_noise (β : ℝ) : IsProbabilityMeasure (noise β) := by
  unfold noise
  infer_instance

omit [FiniteDimensional ℝ E] in
/-- The map `(y, e) ↦ (y, (γ ⟪y, w⟫ + e) mod 1)` is measurable. -/
private theorem measurable_clweMap (w : E) (γ : ℝ) :
    Measurable fun p : E × ℝ => (p.1, Int.fract (γ * ⟪p.1, w⟫ + p.2)) := by
  refine measurable_fst.prodMk (measurable_fract.comp ?_)
  exact ((continuous_const.mul (continuous_fst.inner continuous_const)).add
    continuous_snd).measurable

/-- **The CLWE distribution is a probability measure.** Let $E$ be a finite-dimensional real
inner product space, let $w \in E$ and let $\beta, \gamma$ be real. The law of
$(y, (\gamma \langle y, w \rangle + e) \bmod 1)$, where $(y, e)$ has law
$D_E \otimes D_{\mathbb{R}, \beta}$, with $D_E$ the Gaussian measure on $E$ of mean $0$ and
covariance $I / (2\pi)$ and $D_{\mathbb{R}, \beta}$ the Gaussian measure on $\mathbb{R}$ of mean
$0$ and variance $\beta^2 / (2\pi)$, is a probability measure.

Source: derived here, for the CLWE distribution of [J. Bruna, O. Regev, M. J. Song and Y. Tang,
*Continuous LWE* (Definition 2.18)][bruna2020continuous]. -/
instance isProbabilityMeasure_clweDistribution (w : E) (β γ : ℝ) :
    IsProbabilityMeasure (clweDistribution w β γ) := by
  unfold clweDistribution
  infer_instance

/-- **The null distribution is a probability measure.** Let $E$ be a finite-dimensional real
inner product space. The product of the Gaussian measure on $E$ of mean $0$ and covariance
$I / (2\pi)$ and the uniform distribution on $[0, 1)$ is a probability measure.

Source: derived here, for the distribution $D_{\mathbb{R}^n} \times U$ of [J. Bruna, O. Regev,
M. J. Song and Y. Tang, *Continuous LWE* (Definition 2.20)][bruna2020continuous]. -/
instance isProbabilityMeasure_nullDistribution : IsProbabilityMeasure (nullDistribution E) := by
  have : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩
  unfold nullDistribution
  infer_instance

/-- **The uniform distribution on the sphere is a probability measure.** Let $E$ be a nonzero
finite-dimensional real inner product space with its Lebesgue measure and $\sigma$ the surface
measure of its unit sphere $S$. Then $\sigma / \sigma(S)$, viewed as a measure on $E$, is a
probability measure.

Source: derived here, for the random hidden direction of [J. Bruna, O. Regev, M. J. Song and
Y. Tang, *Continuous LWE* (Definition 2.20)][bruna2020continuous]. -/
instance isProbabilityMeasure_uniformSphere [Nontrivial E] :
    IsProbabilityMeasure (uniformSphere E) := by
  constructor
  have hne : (volume : Measure E).toSphere univ ≠ 0 := by
    rw [Ne, Measure.measure_univ_eq_zero, Measure.toSphere_eq_zero_iff]
    exact not_subsingleton E
  rw [uniformSphere, smul_apply,
    Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hne (measure_ne_top _ _)]

/-- **The uniform distribution lives on the sphere.** Let $E$ be a finite-dimensional real inner
product space. The uniform distribution on its unit sphere $S = \{w : \|w\| = 1\}$ gives no mass
to $E \setminus S$.

Source: derived here, for the random hidden direction of [J. Bruna, O. Regev, M. J. Song and
Y. Tang, *Continuous LWE* (Definition 2.20)][bruna2020continuous]. -/
theorem uniformSphere_compl_sphere : uniformSphere E (Metric.sphere (0 : E) 1)ᶜ = 0 := by
  rw [uniformSphere, smul_apply,
    Measure.map_apply measurable_subtype_coe Metric.isClosed_sphere.measurableSet.compl]
  simp

/-- A lower integral against the noise, through the label map, as an integral over `[0, 1)`. -/
private theorem noise_preimage_fract {β : ℝ} (hβ : 0 < β) (μ : ℝ) {T : Set ℝ}
    (hT : MeasurableSet T) :
    noise β ((fun e => Int.fract (μ + e)) ⁻¹' T) =
      ∫⁻ z in Ico (0 : ℝ) 1, T.indicator 1 z *
        ∑' k : ℤ, ENNReal.ofReal (gaussianFunction β 0 (z + k - μ) / β) := by
  have hmeas : Measurable fun e : ℝ => Int.fract (μ + e) :=
    measurable_fract.comp (measurable_const_add μ)
  set ρ' : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (gaussianFunction β 0 x / β) with hρ'
  have hρm : Measurable ρ' :=
    ENNReal.measurable_ofReal.comp ((continuous_gaussianFunction β 0).measurable.div_const _)
  set F : ℝ → ℝ≥0∞ := fun x => ρ' (x - μ) * T.indicator 1 (Int.fract x) with hF
  have hFm : Measurable F :=
    (hρm.comp (measurable_id.sub_const μ)).mul
      ((measurable_const.indicator hT).comp measurable_fract)
  rw [noise_eq_withDensity hβ, withDensity_apply _ (hmeas hT), ← lintegral_indicator (hmeas hT)]
  have h1 : (fun e => ((fun e => Int.fract (μ + e)) ⁻¹' T).indicator ρ' e) =
      fun e => F (μ + e) := by
    funext e
    by_cases h : Int.fract (μ + e) ∈ T <;> simp [hF, h]
  rw [show (fun x => ENNReal.ofReal (gaussianFunction β 0 x / β)) = ρ' from rfl, h1,
    lintegral_add_left_eq_self F μ, lintegral_eq_setLIntegral_tsum hFm]
  refine setLIntegral_congr_fun measurableSet_Ico fun z hz => ?_
  simp only [hF]
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext k
  rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hz.1, hz.2⟩, mul_comm]

/-- **Density of the CLWE distribution.** Let $E$ be a finite-dimensional real inner product
space with its Lebesgue measure, let $w \in E$, $\beta > 0$ and $\gamma$ real. With
$\rho(y) = \exp(-\pi \|y\|^2)$ and $\rho_\beta(x) = \exp(-\pi x^2 / \beta^2)$, let $D_E$ be the
Gaussian measure on $E$ of mean $0$ and covariance $I / (2\pi)$ and $D_{\mathbb{R}, \beta}$ the
Gaussian measure on $\mathbb{R}$ of mean $0$ and variance $\beta^2 / (2\pi)$. Then the law of
$(y, (\gamma \langle y, w \rangle + e) \bmod 1)$, where $(y, e)$ has law
$D_E \otimes D_{\mathbb{R}, \beta}$, has the density

$$f(y, z) = \rho(y) \sum_{k \in \mathbb{Z}} \frac{\rho_\beta(z + k - \gamma \langle y, w \rangle)}
{\beta}$$

for $z \in [0, 1)$, and $0$ for other $z$, with respect to the Lebesgue measure on
$E \times \mathbb{R}$.

Source: derived here, for the density of the CLWE distribution in [J. Bruna, O. Regev,
M. J. Song and Y. Tang, *Continuous LWE* (Definition 2.18)][bruna2020continuous], which gives it
there up to a constant factor. -/
theorem clweDistribution_eq_withDensity (w : E) {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    clweDistribution w β γ = (volume : Measure (E × ℝ)).withDensity (clweDensity w β γ) := by
  ext S hS
  set ρ' : E → ℝ≥0∞ := fun y => ENNReal.ofReal (gaussianFunction 1 0 y) with hρ'
  have hρm : Measurable ρ' :=
    ENNReal.measurable_ofReal.comp (continuous_gaussianFunction 1 0).measurable
  set σ : E × ℝ → ℝ≥0∞ := fun p =>
    ∑' k : ℤ, ENNReal.ofReal (gaussianFunction β 0 (p.2 + k - γ * ⟪p.1, w⟫) / β) with hσ
  have hσm : Measurable σ := by
    refine Measurable.tsum fun k => ENNReal.measurable_ofReal.comp ?_
    refine Measurable.div_const ((continuous_gaussianFunction β 0).measurable.comp ?_) _
    exact ((continuous_snd.add continuous_const).sub
      (continuous_const.mul (continuous_fst.inner continuous_const))).measurable
  have hdens : Measurable (clweDensity w β γ) :=
    Measurable.indicator (hρm.comp measurable_fst |>.mul hσm)
      (MeasurableSet.univ.prod measurableSet_Ico)
  have hG : Measurable fun p : E × ℝ => S.indicator 1 p * σ p :=
    (measurable_const.indicator hS).mul hσm
  have hL : clweDistribution w β γ S =
      ∫⁻ y, ρ' y * ∫⁻ z in Ico (0 : ℝ) 1, S.indicator 1 (y, z) * σ (y, z) := by
    rw [clweDistribution, Measure.map_apply (measurable_clweMap w γ) hS,
      Measure.prod_apply (measurable_clweMap w γ hS)]
    have hinner : ∀ y : E, noise β (Prod.mk y ⁻¹'
        ((fun p : E × ℝ => (p.1, Int.fract (γ * ⟪p.1, w⟫ + p.2))) ⁻¹' S)) =
        ∫⁻ z in Ico (0 : ℝ) 1, S.indicator 1 (y, z) * σ (y, z) := by
      intro y
      have hpre : Prod.mk y ⁻¹'
          ((fun p : E × ℝ => (p.1, Int.fract (γ * ⟪p.1, w⟫ + p.2))) ⁻¹' S) =
          (fun e => Int.fract (γ * ⟪y, w⟫ + e)) ⁻¹' (Prod.mk y ⁻¹' S) := rfl
      rw [hpre, noise_preimage_fract hβ _ (measurable_prodMk_left hS)]
      rfl
    simp only [hinner]
    rw [gaussian_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ hρm
      (hG.lintegral_prod_right' (ν := volume.restrict (Ico (0 : ℝ) 1)))]
    rfl
  have hR : (volume : Measure (E × ℝ)).withDensity (clweDensity w β γ) S =
      ∫⁻ y, ρ' y * ∫⁻ z in Ico (0 : ℝ) 1, S.indicator 1 (y, z) * σ (y, z) := by
    rw [withDensity_apply _ hS, ← lintegral_indicator hS, Measure.volume_eq_prod,
      lintegral_prod _ (hdens.indicator hS).aemeasurable]
    congr 1
    funext y
    have hFy : Measurable fun z => S.indicator 1 (y, z) * σ (y, z) :=
      hG.comp measurable_prodMk_left
    rw [← lintegral_const_mul _ hFy, ← lintegral_indicator measurableSet_Ico]
    congr 1
    funext z
    by_cases hz : z ∈ Ico (0 : ℝ) 1 <;> by_cases hyz : (y, z) ∈ S <;>
      simp [clweDensity, hz, hyz, hσ, hρ', mul_comm]
  rw [hL, hR]

/-- **Rotations preserve the Gaussian.** Let $E$ be a finite-dimensional real inner product space
and $R : E \to E$ a linear isometry onto $E$. The image under $R$ of the Gaussian measure on $E$
of mean $0$ and covariance $I / (2\pi)$ is that measure itself.

Source: derived here, for the distribution $D_{\mathbb{R}^n}$ of [J. Bruna, O. Regev,
M. J. Song and Y. Tang, *Continuous LWE* (Claim 2.22)][bruna2020continuous]. -/
theorem map_gaussian (R : E ≃ₗᵢ[ℝ] E) : (gaussian E).map R = gaussian E := by
  have hRm : Measurable R := R.continuous.measurable
  have hsm : Measurable fun y : E => (Real.sqrt (2 * Real.pi))⁻¹ • y := by fun_prop
  have hcomm : (R ∘ fun y : E => (Real.sqrt (2 * Real.pi))⁻¹ • y) =
      (fun y : E => (Real.sqrt (2 * Real.pi))⁻¹ • y) ∘ R := by
    funext y
    simp
  rw [gaussian, Measure.map_map hRm hsm, hcomm, ← Measure.map_map hsm hRm,
    ProbabilityTheory.stdGaussian_map]

/-- **A rotation turns the hidden direction.** Let $E$ be a finite-dimensional real inner product
space, let $w \in E$, let $\beta, \gamma$ be real and let $R : E \to E$ be a linear isometry onto
$E$. Let $A_{w, \beta, \gamma}$ be the law of $(y, (\gamma \langle y, w \rangle + e) \bmod 1)$,
where $(y, e)$ has law $D_E \otimes D_{\mathbb{R}, \beta}$, with $D_E$ the Gaussian measure on
$E$ of mean $0$ and covariance $I / (2\pi)$ and $D_{\mathbb{R}, \beta}$ the Gaussian measure on
$\mathbb{R}$ of mean $0$ and variance $\beta^2 / (2\pi)$. Then the image of
$A_{w, \beta, \gamma}$ under $(y, z) \mapsto (R y, z)$ is $A_{R w, \beta, \gamma}$.

Source: derived here, for the reduction in the proof of Claim 2.22 of [J. Bruna, O. Regev,
M. J. Song and Y. Tang, *Continuous LWE*][bruna2020continuous]. -/
theorem map_clweDistribution (R : E ≃ₗᵢ[ℝ] E) (w : E) (β γ : ℝ) :
    (clweDistribution w β γ).map (Prod.map R id) = clweDistribution (R w) β γ := by
  have hRm : Measurable R := R.continuous.measurable
  have hP : Measurable (Prod.map R (id : ℝ → ℝ)) := hRm.prodMap measurable_id
  rw [clweDistribution, Measure.map_map hP (measurable_clweMap w γ)]
  have hcomm : (Prod.map R id) ∘ (fun p : E × ℝ => (p.1, Int.fract (γ * ⟪p.1, w⟫ + p.2))) =
      (fun p : E × ℝ => (p.1, Int.fract (γ * ⟪p.1, R w⟫ + p.2))) ∘ Prod.map R id := by
    funext p
    simp [LinearIsometryEquiv.inner_map_map]
  rw [hcomm, ← Measure.map_map (measurable_clweMap (R w) γ) hP,
    ← Measure.map_prod_map _ _ hRm measurable_id, map_gaussian, Measure.map_id, clweDistribution]

/-- **A rotation leaves the null distribution unchanged.** Let $E$ be a finite-dimensional real
inner product space and $R : E \to E$ a linear isometry onto $E$. The image of $D_E \otimes U$,
where $D_E$ is the Gaussian measure on $E$ of mean $0$ and covariance $I / (2\pi)$ and $U$ is the
uniform distribution on $[0, 1)$, under $(y, z) \mapsto (R y, z)$ is $D_E \otimes U$.

Source: derived here, for the reduction in the proof of Claim 2.22 of [J. Bruna, O. Regev,
M. J. Song and Y. Tang, *Continuous LWE*][bruna2020continuous]. -/
theorem map_nullDistribution (R : E ≃ₗᵢ[ℝ] E) :
    (nullDistribution E).map (Prod.map R id) = nullDistribution E := by
  rw [nullDistribution, ← Measure.map_prod_map _ _ R.continuous.measurable measurable_id,
    map_gaussian, Measure.map_id]

/-- The map sending a direction and `m` pairs `(yᵢ, eᵢ)` to the `m` samples is measurable. -/
private theorem measurable_plantedMap (m : ℕ) (γ : ℝ) :
    Measurable fun p : E × (Fin m → E × ℝ) => fun i =>
      ((p.2 i).1, Int.fract (γ * ⟪(p.2 i).1, p.1⟫ + (p.2 i).2)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have hc : Continuous fun p : E × (Fin m → E × ℝ) => p.2 i :=
    (continuous_apply i).comp continuous_snd
  refine (measurable_fst.comp hc.measurable).prodMk (measurable_fract.comp ?_)
  exact ((continuous_const.mul ((continuous_fst.comp hc).inner continuous_fst)).add
    (continuous_snd.comp hc)).measurable

/-- **The planted distribution averages over the hidden direction.** Let $E$ be a
finite-dimensional real inner product space, let $m \in \mathbb{N}$ and $\beta, \gamma$ real, and
let $\sigma$ be the uniform distribution on the unit sphere of $E$. Let $A_{w, \beta, \gamma}$ be
the law of $(y, (\gamma \langle y, w \rangle + e) \bmod 1)$, where $(y, e)$ has law
$D_E \otimes D_{\mathbb{R}, \beta}$, with $D_E$ the Gaussian measure on $E$ of mean $0$ and
covariance $I / (2\pi)$ and $D_{\mathbb{R}, \beta}$ the Gaussian measure on $\mathbb{R}$ of mean
$0$ and variance $\beta^2 / (2\pi)$. Then for every measurable set $S$ of $m$-tuples of samples,
the planted distribution, the law of the samples
$(y_i, (\gamma \langle y_i, w \rangle + e_i) \bmod 1)$ with $w \sim \sigma$ the same for all
samples and independent pairs $(y_i, e_i)$ of law $D_E \otimes D_{\mathbb{R}, \beta}$, gives $S$
the mass

$$\int A_{w, \beta, \gamma}^{\otimes m}(S) \, d\sigma(w).$$

Source: derived here, for the decision problem of [J. Bruna, O. Regev, M. J. Song and Y. Tang,
*Continuous LWE* (Definition 2.20)][bruna2020continuous]. -/
theorem plantedSamples_apply (m : ℕ) (β γ : ℝ) {S : Set (Fin m → E × ℝ)}
    (hS : MeasurableSet S) :
    plantedSamples m β γ S =
      ∫⁻ w, Measure.pi (fun _ : Fin m => clweDistribution w β γ) S ∂(uniformSphere E) := by
  rw [plantedSamples, Measure.map_apply (measurable_plantedMap m γ) hS,
    Measure.prod_apply (measurable_plantedMap m γ hS)]
  congr 1
  funext w
  have hmap : (Measure.pi fun _ : Fin m => (gaussian E).prod (noise β)).map
      (fun x i => ((x i).1, Int.fract (γ * ⟪(x i).1, w⟫ + (x i).2))) =
      Measure.pi fun _ : Fin m => clweDistribution w β γ :=
    Measure.pi_map_pi fun _ => (measurable_clweMap w γ).aemeasurable
  have hgm : Measurable fun x : Fin m → E × ℝ => fun i =>
      ((x i).1, Int.fract (γ * ⟪(x i).1, w⟫ + (x i).2)) :=
    measurable_pi_iff.mpr fun i => (measurable_clweMap w γ).comp (measurable_pi_apply i)
  rw [← hmap, Measure.map_apply hgm hS]
  rfl

end Cslib.MachineLearning.ContinuousLWE
