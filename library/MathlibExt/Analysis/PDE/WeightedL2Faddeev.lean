/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weighted $L^2_\delta$ spaces and the conjugated Faddeev Laplacian

* `weightedL2 d δ`: the weighted Hilbert space $L^2_\delta(\mathbb{R}^d)$.
* `norm_weightedL2`: the norm of $L^2_\delta(\mathbb{R}^d)$.
* `conjugatedLaplacian ζ ψ`: the conjugated Laplacian $L_\zeta \psi$.
* `faddeevSymbol ζ ξ`: the polynomial $p_\zeta(\xi) = |\xi|^2 - 2 i \zeta \cdot \xi$.
* `faddeevInverse ζ f`: Faddeev's inverse operator $G_\zeta$ on Schwartz functions.
-/

public section

namespace MathlibExt.Analysis.PDE.WeightedL2Faddeev

open MeasureTheory Complex
open scoped Laplacian SchwartzMap

/-- **The weighted Hilbert space $L^2_\delta(\mathbb{R}^d)$.** For a natural number $d$ and a real
weight $\delta$, $L^2_\delta(\mathbb{R}^d)$ is the space of measurable complex-valued functions $f$
on $\mathbb{R}^d$, identified when they agree almost everywhere, whose norm

$$
\|f\|_{L^2_\delta(\mathbb{R}^d)} = \left( \int_{\mathbb{R}^d} (1 + |x|^2)^\delta |f(x)|^2\, dx
\right)^{1/2}
$$

is finite; here $|x|$ is the Euclidean norm of $x$ and $dx$ is Lebesgue measure. It is the space of
square-integrable functions for the measure with density $(1 + |x|^2)^\delta$ with respect to
Lebesgue measure, with that norm. The page takes $d \ge 2$; the space is defined for every $d$.

Source: as defined on the repository page [Weighted $L^2_\delta$ spaces and the conjugated Faddeev
Laplacian](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Analysis/partial-differential-equations/elliptic-equations/elliptic-rigidity-extrema-and-inverse-problems/inverse-conductivity-problem/weighted-l2-spaces-and-faddeev-operator.md),
which credits [J. Sylvester and G. Uhlmann, *A global uniqueness theorem for an inverse boundary
value problem* (Section 2)][sylvester1987globaluniqueness] (not read; unverified) and
[G. Uhlmann, *Electrical impedance tomography and Calderón's problem*
(Section 3.1)][uhlmann2009electrical] (not read; unverified) -/
noncomputable abbrev weightedL2 (d : ℕ) (δ : ℝ) :=
  Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
    fun x => ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ δ))

/-- **The norm of $L^2_\delta(\mathbb{R}^d)$.** For a natural number $d$, a real weight $\delta$
and an element $f$ of the weighted Hilbert space $L^2_\delta(\mathbb{R}^d)$ of complex-valued
functions on $\mathbb{R}^d$ that are square integrable for the measure with density
$(1 + |x|^2)^\delta$ with respect to Lebesgue measure,

$$
\|f\| = \left( \int_{\mathbb{R}^d} (1 + |x|^2)^\delta |f(x)|^2\, dx \right)^{1/2}.
$$

Source: derived here. -/
theorem norm_weightedL2 {d : ℕ} {δ : ℝ} (f : weightedL2 d δ) :
    ‖f‖ = Real.sqrt (∫ x, (1 + ‖x‖ ^ 2) ^ δ * ‖f x‖ ^ 2) := by
  have hw : Measurable fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ δ) :=
    ((measurable_norm.pow_const 2).const_add 1).pow_const δ |>.ennreal_ofReal
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _),
    integral_withDensity_eq_integral_toReal_smul hw
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, smul_eq_mul, Real.rpow_two, one_div]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hx : 0 ≤ (1 + ‖x‖ ^ 2) ^ δ := Real.rpow_nonneg (by positivity) δ
  simp only [ENNReal.toReal_ofReal hx]

/-- **The conjugated Laplacian.** For a natural number $d$, a complex vector
$\zeta = (\zeta_1, \dots, \zeta_d) \in \mathbb{C}^d$ and a complex-valued function $\psi$ on
$\mathbb{R}^d$, the conjugated Laplacian of $\psi$ is the function

$$
L_\zeta(\psi)(x) = e^{-x \cdot \zeta}\, (-\Delta)\bigl(e^{y \cdot \zeta} \psi(y)\bigr)(x),
$$

where $x \cdot \zeta = \sum_{j=1}^d x_j \zeta_j$ and $\Delta = \sum_{j=1}^d \partial_j^2$ is the
Laplacian in the variable $y \in \mathbb{R}^d$, so that $L_\zeta$ is the Laplacian conjugated by
the exponential $e^{x \cdot \zeta}$. The page takes $\zeta \ne 0$ with
$\zeta \cdot \zeta = \sum_{j=1}^d \zeta_j^2 = 0$; the formula is defined for every $\zeta$.
Derivatives are Fréchet derivatives, each read as $0$ at the points where it does not exist, so
$L_\zeta(\psi)(x) = 0$ when the derivative of $y \mapsto e^{y \cdot \zeta} \psi(y)$ is not
differentiable at $x$.

Source: as defined on the repository page [Weighted $L^2_\delta$ spaces and the conjugated Faddeev
Laplacian](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Analysis/partial-differential-equations/elliptic-equations/elliptic-rigidity-extrema-and-inverse-problems/inverse-conductivity-problem/weighted-l2-spaces-and-faddeev-operator.md),
which credits [J. Sylvester and G. Uhlmann, *A global uniqueness theorem for an inverse boundary
value problem* (Section 2)][sylvester1987globaluniqueness] (not read; unverified) and
[G. Uhlmann, *Electrical impedance tomography and Calderón's problem*
(Section 3.1)][uhlmann2009electrical] (not read; unverified) -/
noncomputable def conjugatedLaplacian {d : ℕ} (ζ : Fin d → ℂ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  cexp (-∑ j, (x j : ℂ) * ζ j) *
    -(Δ (fun y : EuclideanSpace ℝ (Fin d) => cexp (∑ j, (y j : ℂ) * ζ j) * ψ y)) x

/-- **The conjugated Laplacian, unfolded.** For a natural number $d$, a complex vector
$\zeta \in \mathbb{C}^d$, a complex-valued function $\psi$ on $\mathbb{R}^d$ and a point
$x \in \mathbb{R}^d$, the conjugated Laplacian of $\psi$ at $x$ is
$e^{-x \cdot \zeta}$ times $-\Delta\bigl(e^{y \cdot \zeta} \psi(y)\bigr)$ at $y = x$, where
$x \cdot \zeta = \sum_{j=1}^d x_j \zeta_j$ and $\Delta = \sum_{j=1}^d \partial_j^2$.

Source: derived here. -/
theorem conjugatedLaplacian_apply {d : ℕ} (ζ : Fin d → ℂ) (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    conjugatedLaplacian ζ ψ x = cexp (-∑ j, (x j : ℂ) * ζ j) *
      -(Δ (fun y : EuclideanSpace ℝ (Fin d) => cexp (∑ j, (y j : ℂ) * ζ j) * ψ y)) x := by
  rw [conjugatedLaplacian]

/-- **The symbol $p_\zeta$.** For a natural number $d$, a complex vector
$\zeta = (\zeta_1, \dots, \zeta_d) \in \mathbb{C}^d$ and $\xi \in \mathbb{R}^d$,

$$
p_\zeta(\xi) = |\xi|^2 - 2 i\, \zeta \cdot \xi,
$$

where $|\xi|$ is the Euclidean norm and $\zeta \cdot \xi = \sum_{j=1}^d \zeta_j \xi_j$. The page
calls it the symbol of the conjugated Laplacian $L_\zeta$ under the Fourier transform
$\widehat{f}(\xi) = \int_{\mathbb{R}^d} e^{-i x \cdot \xi} f(x)\, dx$. The page takes $d \ge 2$ and
$\zeta \ne 0$ with $\zeta \cdot \zeta = \sum_{j=1}^d \zeta_j^2 = 0$; the formula is defined for
every $\zeta$ and $d$.

Source: as defined on the repository page [Weighted $L^2_\delta$ spaces and the conjugated Faddeev
Laplacian](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Analysis/partial-differential-equations/elliptic-equations/elliptic-rigidity-extrema-and-inverse-problems/inverse-conductivity-problem/weighted-l2-spaces-and-faddeev-operator.md),
which credits [J. Sylvester and G. Uhlmann, *A global uniqueness theorem for an inverse boundary
value problem* (Section 2)][sylvester1987globaluniqueness] (not read; unverified) and
[G. Uhlmann, *Electrical impedance tomography and Calderón's problem*
(Section 3.1)][uhlmann2009electrical] (not read; unverified) -/
noncomputable def faddeevSymbol {d : ℕ} (ζ : Fin d → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (‖ξ‖ ^ 2 : ℂ) - 2 * I * ∑ j, ζ j * (ξ j : ℂ)

/-- **The symbol $p_\zeta$, unfolded.** For a natural number $d$, a complex vector
$\zeta \in \mathbb{C}^d$ and $\xi \in \mathbb{R}^d$, the symbol of the conjugated Laplacian is
$p_\zeta(\xi) = |\xi|^2 - 2 i \sum_{j=1}^d \zeta_j \xi_j$, where $|\xi|$ is the Euclidean norm.

Source: derived here. -/
theorem faddeevSymbol_apply {d : ℕ} (ζ : Fin d → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    faddeevSymbol ζ ξ = (‖ξ‖ ^ 2 : ℂ) - 2 * I * ∑ j, ζ j * (ξ j : ℂ) := by
  rw [faddeevSymbol]

/-- **Faddeev's inverse operator.** Let $d$ be a natural number and let
$\zeta = (\zeta_1, \dots, \zeta_d) \in \mathbb{C}^d$ be nonzero with
$\zeta \cdot \zeta = \sum_{j=1}^d \zeta_j^2 = 0$. For a Schwartz function $f$ on $\mathbb{R}^d$ with
complex values, write $\widehat{f}(\xi) = \int_{\mathbb{R}^d} e^{-i y \cdot \xi} f(y)\, dy$ for its
Fourier transform and $p_\zeta(\xi) = |\xi|^2 - 2 i \sum_{j=1}^d \zeta_j \xi_j$ for the symbol of
the conjugated Laplacian. Faddeev's inverse operator sends $f$ to the function

$$
G_\zeta f(x) = (2\pi)^{-d} \int_{\mathbb{R}^d} e^{i x \cdot \xi}\, p_\zeta(\xi)^{-1}\,
\widehat{f}(\xi)\, d\xi,
$$

the inverse Fourier integral of $p_\zeta^{-1} \widehat{f}$; this is the page's definition
$\widehat{G_\zeta f} = p_\zeta^{-1} \widehat{f}$. Here $x \cdot \xi$ is the Euclidean inner
product, and on the zero set of $p_\zeta$ the factor $p_\zeta(\xi)^{-1}$ is read as $0$. The page
takes $d \ge 2$; a nonzero $\zeta$ with $\zeta \cdot \zeta = 0$ exists only then. The integrals are
Bochner integrals, so a non-integrable integrand gives $0$. The inner integral $\widehat{f}(\xi)$
exists for every Schwartz function $f$; the existence of the outer integral rests on the page's
statement that $p_\zeta^{-1}$ is locally integrable for $d \ge 2$.

Source: as defined on the repository page [Weighted $L^2_\delta$ spaces and the conjugated Faddeev
Laplacian](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Analysis/partial-differential-equations/elliptic-equations/elliptic-rigidity-extrema-and-inverse-problems/inverse-conductivity-problem/weighted-l2-spaces-and-faddeev-operator.md),
which credits [J. Sylvester and G. Uhlmann, *A global uniqueness theorem for an inverse boundary
value problem* (Section 2)][sylvester1987globaluniqueness] (not read; unverified) and
[G. Uhlmann, *Electrical impedance tomography and Calderón's problem*
(Section 3.1)][uhlmann2009electrical] (not read; unverified) -/
noncomputable def faddeevInverse {d : ℕ} (ζ : {ζ : Fin d → ℂ // ζ ≠ 0 ∧ ∑ j, ζ j ^ 2 = 0})
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((2 * Real.pi : ℂ) ^ d)⁻¹ * ∫ ξ, cexp (I * (inner ℝ x ξ : ℂ)) * (faddeevSymbol ζ.1 ξ)⁻¹ *
    ∫ y, cexp (-(I * (inner ℝ y ξ : ℂ))) * f y

/-- **Faddeev's inverse operator, unfolded.** Let $d$ be a natural number and let
$\zeta \in \mathbb{C}^d$ be nonzero with $\zeta \cdot \zeta = 0$. For a complex-valued Schwartz
function $f$ on $\mathbb{R}^d$ and $x \in \mathbb{R}^d$,

$$
G_\zeta f(x) = (2\pi)^{-d} \int_{\mathbb{R}^d} e^{i x \cdot \xi}\, p_\zeta(\xi)^{-1}
\int_{\mathbb{R}^d} e^{-i y \cdot \xi} f(y)\, dy\, d\xi,
$$

where $p_\zeta(\xi) = |\xi|^2 - 2 i \sum_{j=1}^d \zeta_j \xi_j$, $x \cdot \xi$ is the Euclidean
inner product, and $p_\zeta(\xi)^{-1}$ is read as $0$ where $p_\zeta(\xi) = 0$. The integrals are
Bochner integrals, so a non-integrable integrand gives $0$.

Source: derived here. -/
theorem faddeevInverse_apply {d : ℕ} (ζ : {ζ : Fin d → ℂ // ζ ≠ 0 ∧ ∑ j, ζ j ^ 2 = 0})
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    faddeevInverse ζ f x = ((2 * Real.pi : ℂ) ^ d)⁻¹ * ∫ ξ, cexp (I * (inner ℝ x ξ : ℂ)) *
      (faddeevSymbol ζ.1 ξ)⁻¹ * ∫ y, cexp (-(I * (inner ℝ y ξ : ℂ))) * f y := by
  rw [faddeevInverse]

/-- **Nonzero null vectors need two coordinates.** For a natural number $d$, if some nonzero
$\zeta = (\zeta_1, \dots, \zeta_d) \in \mathbb{C}^d$ satisfies $\zeta \cdot \zeta =
\sum_{j=1}^d \zeta_j^2 = 0$, then $d \ge 2$.

Source: derived here. -/
theorem two_le_of_ne_zero_of_sum_sq_eq_zero {d : ℕ} {ζ : Fin d → ℂ} (hζ : ζ ≠ 0)
    (hsum : ∑ j, ζ j ^ 2 = 0) : 2 ≤ d := by
  by_contra h
  apply hζ
  funext j
  have hd : d = 1 := by have := j.isLt; omega
  subst hd
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  simpa using hsum

end MathlibExt.Analysis.PDE.WeightedL2Faddeev
