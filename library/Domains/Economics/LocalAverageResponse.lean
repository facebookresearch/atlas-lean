/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Local average response in a nonseparable model

For the nonseparable model `Y = m(X, E)` with a real regressor `X` and a vector `E` of
unobservables, this module defines the local average response, its finite-change version and
the property that an observed vector `Z` is a conditioning vector.

Source: J. G. Altonji and R. L. Matzkin, "Cross section and panel data estimators for
nonseparable models with endogenous regressors", *Econometrica* 73(4):1053–1102 (2005),
§2.1, equations (2.1) and (2.3), Assumption 2.1, and the finite-change parameter before (2.5).
https://doi.org/10.1111/j.1468-0262.2005.00609.x
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Domains.Economics.LocalAverageResponse

/-- **Local average response.** For a natural number $n$, any functions
$m, f : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ (curried in Lean) and a real regressor
value $x$, the integral $\int_{\mathbb{R}^n} \partial_x m(x, e)\, f(x, e)\, de$ with respect to
Lebesgue measure on $\mathbb{R}^n$, where $\partial_x m(x, e)$ is the derivative of
$t \mapsto m(t, e)$ at $x$. In the intended reading, $m$ is a structural function of the
regressor and a vector $e$ of unobservables, and $f(x, \cdot)$ is the conditional density of the
unobservables given the regressor value $x$; the definition assumes neither, so $f$ may take
negative values or fail to integrate to $1$. For $n = 0$, $\mathbb{R}^0$ is a single point and
the integral is the value of the integrand there. Lean's conventions apply: the derivative is $0$
where $t \mapsto m(t, e)$ is not differentiable at $x$, and the integral is $0$ when the integrand
is not integrable.

Source: [J. G. Altonji and R. L. Matzkin, *Cross section and panel data estimators for nonseparable
models with endogenous regressors* (§2.1, (2.1) and (2.3),
p. 1060)][altonji2005nonseparable]. What the authors state: in the model $y = m(x, \varepsilon)$,
for $m$ differentiable in $x$, the local average response $\beta(x)$ is the integral of the
partial derivative $m_x(x, \varepsilon)$ against the conditional density
$f(\varepsilon \mid x)$ of the unobservables given $x$. This definition's own conventions, not
the source's: the domains ($\mathbb{R}$ for the regressor, $\mathbb{R}^n$ with Lebesgue measure
for the unobservables), arbitrary functions $m$ and $f$, the case $n = 0$, and the values where
$m$ is not differentiable or the integrand is not integrable. -/
noncomputable def localAverageResponseAt {n : ℕ} (m : ℝ → (Fin n → ℝ) → ℝ)
    (f : ℝ → (Fin n → ℝ) → ℝ) (x : ℝ) : ℝ :=
  ∫ e, deriv (fun t => m t e) x * f x e ∂volume

/-- **Finite-change local average response.** For a natural number $n$, any functions
$m, f : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ (curried in Lean) and real regressor values
$x''$ and $x'$, the integral $\int_{\mathbb{R}^n} (m(x'', e) - m(x', e))\, f(x', e)\, de$ with
respect to Lebesgue measure on $\mathbb{R}^n$: the change of $m$ from $x'$ to $x''$, weighted by
$f$ at the initial value $x'$. In the intended reading, $m$ is a structural function of the
regressor and a vector $e$ of unobservables, and $f(x', \cdot)$ is the conditional density of the
unobservables given the regressor value $x'$; the definition assumes neither, so $f$ may take
negative values or fail to integrate to $1$. For $n = 0$, $\mathbb{R}^0$ is a single point and
the integral is the value of the integrand there; for $x'' = x'$ the value is $0$. Lean's
convention applies: the integral is $0$ when the integrand is not integrable.

Source: [J. G. Altonji and R. L. Matzkin, *Cross section and panel data estimators for nonseparable
models with endogenous regressors* (§2.1, the finite-change
parameter before (2.5), p. 1061)][altonji2005nonseparable]. What the authors state: for two
values $x'$ and $x''$ of the regressor, the finite-change parameter $\beta(x'', x')$ is the
integral of $m(x'', \varepsilon) - m(x', \varepsilon)$ against the conditional density
$f(\varepsilon \mid x')$ of the unobservables at the initial value $x'$. This definition's own
conventions, not the source's: the domains ($\mathbb{R}$ for the regressor, $\mathbb{R}^n$ with
Lebesgue measure for the unobservables), arbitrary functions $m$ and $f$, the case $n = 0$, and
the value when the integrand is not integrable. -/
noncomputable def finiteChangeResponse {n : ℕ} (m : ℝ → (Fin n → ℝ) → ℝ)
    (f : ℝ → (Fin n → ℝ) → ℝ) (x'' x' : ℝ) : ℝ :=
  ∫ e, (m x'' e - m x' e) * f x' e ∂volume

/-- **Conditioning vector.** Let $(\Omega, P)$ be a probability space, $n$ and $k$ natural
numbers, and $X : \Omega \to \mathbb{R}$, $E : \Omega \to \mathbb{R}^n$ and
$Z : \Omega \to \mathbb{R}^k$ maps (the regressor, the unobservables and the observed vector).
Then $Z$ is a conditioning vector for $X$ and $E$ under $P$ when, for almost every value
$(x, z)$ of $(X, Z)$ (almost everywhere for the pushforward of $P$ under $(X, Z)$), Mathlib's
conditional distribution kernel `condDistrib` of $E$ given $(X, Z)$, evaluated at $(x, z)$,
equals the one of $E$ given $Z$, evaluated at $z$. No measurability is assumed. When $X$, $E$
and $Z$ are almost everywhere measurable for $P$ (measurable maps in particular), each kernel
disintegrates the corresponding joint law: the law of $(X, Z)$ combined with the kernel of $E$
given $(X, Z)$ is the law of $((X, Z), E)$, and likewise with $Z$ in place of $(X, Z)$. The
kernels are then conditional laws of $E$ given $(X, Z)$ and given $Z$, and the condition says
that, given $Z$, the law of the unobservables does not depend on the regressor. For a map that
is not almost everywhere measurable, Mathlib defines the pushforward of a nonzero measure to be
an arbitrary Dirac mass, and the kernels built from such pushforwards need not have this
meaning.

Source: [J. G. Altonji and R. L. Matzkin, *Cross section and panel data estimators for nonseparable
models with endogenous regressors* (§2.1, Assumption 2.1,
p. 1060)][altonji2005nonseparable]. What the authors state: the vector $z$ satisfies
$f(\varepsilon \mid x, z) = f(\varepsilon \mid z)$, an equality of conditional densities of the
unobservables. This definition's own conventions, not the source's: the formulation with
Mathlib's conditional distribution kernels holding almost everywhere, the domains
$\mathbb{R}$, $\mathbb{R}^n$ and $\mathbb{R}^k$, and the absence of measurability
assumptions. -/
def IsConditioningVector {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (E : Ω → (Fin n → ℝ)) (Z : Ω → (Fin k → ℝ)) : Prop :=
  ∀ᵐ xz ∂P.map (fun ω => (X ω, Z ω)),
    condDistrib E (fun ω => (X ω, Z ω)) P xz = condDistrib E Z P xz.2

end Domains.Economics.LocalAverageResponse
