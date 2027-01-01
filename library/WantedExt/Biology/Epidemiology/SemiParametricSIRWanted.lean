/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Herd immunity and final size in the SIR model with a transmission function

In the semi-parametric SIR (SPSIR) model of C. Gouriéroux and Y. Lu, *SIR Model with Stochastic
Transmission*, arXiv:2011.07816 (2020), Section 2, the scalar transmission rate of the SIR model
is replaced by a function `a` of the susceptible proportion:
`x' = -a(x) y`, `y' = a(x) y - c y`, `z' = c y`. `IsSolution a c x y z` is a solution on `[0, ∞)`
whose susceptible proportion stays in `(0, 1]`, where `a` is defined. The statement below collects
the source's Propositions 1–3 and 5, Corollary 1 and the first two assertions of Proposition 4: the
monotone limits, the peak of `y`, the implicit solution, the convergence to a herd-immunity level,
the test of the initial data for such a level, and the final size of an epidemic started by a small
proportion `ε` of infected individuals.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SemiParametricSIRWanted

open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- **Solution of the semi-parametric SIR model.** For a transmission function `a : ℝ → ℝ` and a
recovery rate `c`, functions `x y z : ℝ → ℝ` (susceptible, infected and recovered proportions) form
a solution of `x' = -a(x) y`, `y' = a(x) y - c y`, `z' = c y` on `[0, ∞)`: at every `t ≥ 0` they
have these derivatives within `[0, ∞)` (a right derivative at `t = 0`), and the susceptible
proportion `x t` lies in `(0, 1]`, the domain of the transmission function, for every `t ≥ 0`.

Source: C. Gouriéroux and Y. Lu, *SIR Model with Stochastic Transmission*, arXiv:2011.07816
(2020), Section 2.1, system (2.1). -/
def IsSolution (a : ℝ → ℝ) (c : ℝ) (x y z : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → HasDerivWithinAt x (-(a (x t) * y t)) (Ici 0) t) ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt y (a (x t) * y t - c * y t) (Ici 0) t) ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt z (c * y t) (Ici 0) t) ∧
    ∀ t, 0 ≤ t → x t ∈ Ioc 0 1

/-- **Herd immunity and final size in the SIR model with a transmission function** (Gouriéroux
and Lu). Let $a$ be a function that is positive and continuous on $(0, 1]$ and let $c > 0$. A
solution of the semi-parametric SIR model is a triple $(x, y, z)$ of functions on $[0, \infty)$
with

$$\dot x = -a(x)\,y, \qquad \dot y = a(x)\,y - c\,y, \qquad \dot z = c\,y$$

whose susceptible proportion $x(t)$ stays in $(0, 1]$ (`IsSolution`). For every such solution with
$y(0) > 0$, $z(0) \ge 0$ and $x(0) + y(0) + z(0) = 1$:

1. $x$ is strictly decreasing and $z$ strictly increasing on $[0, \infty)$; they converge to limits
   $x(\infty)$, $z(\infty)$, and $y(t) \to 1 - x(\infty) - z(\infty)$.
2. If $x^* \in (0, x(0))$ is the point where $a$ crosses $c$, that is, $a < c$ on $(0, x^*)$ and
   $a > c$ on $(x^*, 1]$ (so $x^* = a^{-1}(c)$ when $a$ is strictly increasing), then $y$ is
   strictly increasing on $[0, t^*]$ and strictly decreasing on $[t^*, \infty)$ for a time
   $t^* > 0$ with $x(t^*) = x^*$. If $a < c$ on $(0, x(0)]$, then $y$ is strictly decreasing on
   $[0, \infty)$. Here, if $a$ is strictly increasing and $c$ is in its image on $(0, 1]$, then the
   crossing is above $x(0)$; $c > a(1)$ for nondecreasing $a$ also gives strict decay, without a
   crossing.
3. For every $t \ge 0$,

   $$t = \int_{x(0)}^{x(t)} \frac{dv}{a(v)\Bigl\{v - x(0) - y(0) - c\int_{x(0)}^{v}
   \frac{du}{a(u)}\Bigr\}}, \qquad y(t) - y(0) = x(0) - x(t) + c\int_{x(0)}^{x(t)}
   \frac{du}{a(u)}.$$

4. If $a$ is nondecreasing on $(0, 1]$ and $v^* \in (0, x(0))$ is a root of the equation
   $v - x(0) - y(0) - c\int_{x(0)}^{v} du/a(u) = 0$, then herd immunity is reached only
   asymptotically: $x(t) \to v^*$ and $x(t) > v^*$ for every $t \ge 0$.

The next statement is about initial data alone. It assumes no solution, so it also covers data
whose susceptible proportion vanishes in finite time.

5. Suppose $a$ is nondecreasing on $(0, 1]$. For all real $x_0, y_0 > 0$ with $x_0 + y_0 \le 1$, the
   equation $v - x_0 - y_0 - c\int_{x_0}^{v} du/a(u) = 0$ has exactly one root in $(0, x_0)$ if and
   only if $c\int_0^{x_0} du/a(u) > x_0 + y_0$, the integral being taken in $[0, \infty]$.

The last statement is about a family of solutions.

6. Suppose $a$ is strictly increasing on $(0, 1]$ and $c\int_0^1 du/a(u) > 1$ (in $[0, \infty]$).
   For all small $\varepsilon > 0$ let $(x_\varepsilon, y_\varepsilon, z_\varepsilon)$ be a
   solution with $x_\varepsilon(0) = 1 - \varepsilon$, $y_\varepsilon(0) = \varepsilon$,
   $z_\varepsilon(0) = 0$ and $x_\varepsilon(t) \to x_\varepsilon(\infty)$. If $a(1) > c$, the
   equation $v - 1 - c\int_1^v du/a(u) = 0$ has a unique root $v_0$ in $(0, 1)$, it lies below every
   $x^* \in (0, 1]$ with $a(x^*) = c$, and $x_\varepsilon(\infty) \to v_0$ as $\varepsilon \to 0^+$;
   if $a(1) \le c$, then $x_\varepsilon(\infty) \to 1$.

The source's transmission function is positive on $(0, 1]$; the continuity of $a$ there, which the
source leaves implicit, makes the integrals of $1/a$ meaningful. The source writes $a^{-1}(c)$ for
the crossing point of item 2. Its reading of the test in item 5 for $x_0$ close to $1$, the
condition $c\int_0^1 du/a(u) > 1$, is not stated here, and neither is the third assertion of
Proposition 4, on the extinction of the susceptible proportion in finite time.

Source: C. Gouriéroux and Y. Lu, *SIR Model with Stochastic Transmission*, arXiv:2011.07816
(2020), Section 2: Proposition 1, Proposition 2, Proposition 3 with Corollary 1, the first two
assertions of Proposition 4, and Proposition 5. -/
public theorem_wanted herdImmunity_finalSize {a : ℝ → ℝ} {c : ℝ}
    (ha : ∀ u ∈ Ioc (0 : ℝ) 1, 0 < a u) (hac : ContinuousOn a (Ioc 0 1)) (hc : 0 < c) :
    (∀ x y z : ℝ → ℝ, IsSolution a c x y z → 0 < y 0 → 0 ≤ z 0 → x 0 + y 0 + z 0 = 1 →
      (StrictAntiOn x (Ici 0) ∧ StrictMonoOn z (Ici 0) ∧
        ∃ xInf zInf : ℝ, Tendsto x atTop (𝓝 xInf) ∧ Tendsto z atTop (𝓝 zInf) ∧
          Tendsto y atTop (𝓝 (1 - xInf - zInf))) ∧
      (∀ xs ∈ Ioo 0 (x 0), (∀ u ∈ Ioo 0 xs, a u < c) → (∀ u ∈ Ioc xs 1, c < a u) →
        ∃ ts, 0 < ts ∧ x ts = xs ∧ StrictMonoOn y (Icc 0 ts) ∧ StrictAntiOn y (Ici ts)) ∧
      ((∀ u ∈ Ioc 0 (x 0), a u < c) → StrictAntiOn y (Ici 0)) ∧
      (∀ t, 0 ≤ t →
        t = ∫ v in x 0..x t, 1 / (a v * (v - x 0 - y 0 - c * ∫ u in x 0..v, 1 / a u)) ∧
        y t - y 0 = x 0 - x t + c * ∫ u in x 0..x t, 1 / a u) ∧
      (MonotoneOn a (Ioc 0 1) →
        ∀ v ∈ Ioo 0 (x 0), v - x 0 - y 0 - c * ∫ u in x 0..v, 1 / a u = 0 →
          Tendsto x atTop (𝓝 v) ∧ ∀ t, 0 ≤ t → v < x t)) ∧
    (MonotoneOn a (Ioc 0 1) → ∀ x₀ y₀ : ℝ, 0 < x₀ → 0 < y₀ → x₀ + y₀ ≤ 1 →
      ((∃! v, v ∈ Ioo 0 x₀ ∧ v - x₀ - y₀ - c * ∫ u in x₀..v, 1 / a u = 0) ↔
        ENNReal.ofReal (x₀ + y₀) <
          ENNReal.ofReal c * ∫⁻ u in Ioc 0 x₀, ENNReal.ofReal (1 / a u))) ∧
    (StrictMonoOn a (Ioc 0 1) →
      1 < ENNReal.ofReal c * ∫⁻ u in Ioc 0 1, ENNReal.ofReal (1 / a u) →
      ∀ (x y z : ℝ → ℝ → ℝ) (xInf : ℝ → ℝ),
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSolution a c (x ε) (y ε) (z ε) ∧ x ε 0 = 1 - ε ∧
          y ε 0 = ε ∧ z ε 0 = 0 ∧ Tendsto (x ε) atTop (𝓝 (xInf ε))) →
        (c < a 1 →
          ∃ v₀ ∈ Ioo (0 : ℝ) 1, v₀ - 1 - c * ∫ u in (1 : ℝ)..v₀, 1 / a u = 0 ∧
            (∀ v ∈ Ioo (0 : ℝ) 1, v - 1 - c * ∫ u in (1 : ℝ)..v, 1 / a u = 0 → v = v₀) ∧
            (∀ xs ∈ Ioc (0 : ℝ) 1, a xs = c → v₀ < xs) ∧
            Tendsto xInf (𝓝[>] 0) (𝓝 v₀)) ∧
        (a 1 ≤ c → Tendsto xInf (𝓝[>] 0) (𝓝 1)))

end WantedExt.Biology.Epidemiology.SemiParametricSIRWanted
