/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ChemostatFlocculation

/-!
# The chemostat with flocculation: the reduction on the whole half-line

`Domains.Biology.Dynamics.ChemostatFlocculation.tendstoUniformlyOn_reduction` proves, under its
hypotheses, for given solutions of the chemostat with flocculation from an initial state
$(S_0, u_0, v_0)$ with $u_0 + v_0 \ge 0$ and of the reduced chemostat from the matching state
$(S_0, u_0 + v_0)$, that as the flocculation and splitting rates $a/\varepsilon$ and
$b/\varepsilon$ grow, the substrate $S$ and the total biomass $u + v$ converge uniformly on
$[0, T]$ to the reduced solution $(\bar S, \bar x)$, while the isolated biomass $u$ and the biomass
$v$ in flocs converge to $p(\bar x)\bar x$ and $(1 - p(\bar x))\bar x$, with $p(x) = b/(b + ax)$,
uniformly on $[t_0, T]$ for every $t_0 > 0$. This module states the extension to $[0, \infty)$
and $[t_0, \infty)$, for the same matching initial states with $S_0 \ge 0$, $u_0 > 0$ and
$v_0 \ge 0$, when the reduced solution converges to an equilibrium that is asymptotically stable.
-/

public section

open Filter Set
open scoped Topology
open Domains.Biology.Dynamics.ChemostatFlocculation

namespace WantedExt.Biology.ChemostatFlocculationWanted

/-- **The slow-fast reduction of the chemostat with flocculation on the half-line.** Let
$f, g : \mathbb{R} \to \mathbb{R}$ be continuously differentiable on $\mathbb{R}$, let $a, b > 0$,
and let $D$, $S_{in}$, $D_0$ and $D_1$ be real numbers. For $\varepsilon > 0$, consider the
chemostat with flocculation, for substrate $S$, isolated biomass $u$ and biomass $v$ in flocs,

$$\dot S = D(S_{in} - S) - f(S)u - g(S)v,$$

$$\dot u = (f(S) - D_0)u - \frac{a}{\varepsilon}(u + v)u + \frac{b}{\varepsilon}v,$$

$$\dot v = (g(S) - D_1)v + \frac{a}{\varepsilon}(u + v)u - \frac{b}{\varepsilon}v,$$

and the reduced chemostat $\dot S = D(S_{in} - S) - \mu(S, x)x$, $\dot x = (\mu(S, x) - d(x))x$, for
substrate $S$ and total biomass $x$, with

$$\mu(S, x) = \frac{b f(S) + a x g(S)}{b + ax}, \qquad d(x) = \frac{b D_0 + a x D_1}{b + ax},$$

where a quotient by $0$ is read as $0$. Let $(S_0, u_0, v_0)$ be an initial state with $S_0 \ge 0$,
$u_0 > 0$ and $v_0 \ge 0$, and let $(\bar S, \bar x)$ solve the reduced chemostat on $[0, \infty)$
with $(\bar S(0), \bar x(0)) = (S_0, u_0 + v_0)$. Assume that $(\bar S(t), \bar x(t))$ tends, as
$t \to \infty$, to an equilibrium $E$ of the reduced chemostat that is asymptotically stable: for
every $\eta > 0$ there is $\delta > 0$ such that every solution $y$ on an interval $[0, \tau]$ with
$\|y(0) - E\| < \delta$ satisfies $\|y(t) - E\| < \eta$ for all $t \in [0, \tau]$, and there is
$\delta > 0$ such that every solution $y$ on $[0, \infty)$ with $\|y(0) - E\| < \delta$ tends to
$E$. For every small enough $\varepsilon > 0$, let $(S_\varepsilon, u_\varepsilon, v_\varepsilon)$
solve the chemostat with flocculation on $[0, \infty)$ with initial state $(S_0, u_0, v_0)$. A
solution on an interval is a curve whose derivative within the interval (one-sided at an end) is the
right-hand side at every time of the interval; the norm is the maximum norm on $(S, x)$; and the
existence of the solutions $(\bar S, \bar x)$ and $(S_\varepsilon, u_\varepsilon, v_\varepsilon)$ is
assumed.

Then, as $\varepsilon \to 0^+$, $S_\varepsilon \to \bar S$ and
$u_\varepsilon + v_\varepsilon \to \bar x$ uniformly on $[0, \infty)$, and, for every $t_0 > 0$,
$u_\varepsilon \to p(\bar x)\bar x$ and $v_\varepsilon \to (1 - p(\bar x))\bar x$ uniformly on
$[t_0, \infty)$, where $p(x) = \frac{b}{b + ax}$.

Source: [Fekih-Salem, Harmand, Lobry, Rapaport and Sari, *Extensions of the chemostat model with
flocculation* (§3, Theorem 3.1, last sentence,
p. 5)][fekihsalem2011flocculation] (not read; unverified), which states it there without regularity
assumptions on $f$ and $g$; the continuous differentiability of $f$ and $g$ on all of $\mathbb{R}$
is a hypothesis added here. -/
theorem_wanted tendstoUniformlyOn_Ici_reduction {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) {D Sin D₀ D₁ a b : ℝ} (ha : 0 < a) (hb : 0 < b) {S₀ u₀ v₀ : ℝ}
    (hS₀ : 0 ≤ S₀) (hu₀ : 0 < u₀) (hv₀ : 0 ≤ v₀) {Y : ℝ → ℝ × ℝ}
    (hY : IsIntegralCurveOn Y
      (fun _ ↦ reducedField (reducedGrowth f g a b) (reducedRemoval a b D₀ D₁) D Sin) (Ici 0))
    (hY₀ : Y 0 = (S₀, u₀ + v₀)) {E : ℝ × ℝ}
    (hE : reducedField (reducedGrowth f g a b) (reducedRemoval a b D₀ D₁) D Sin E = 0)
    (hstable : ∀ η > 0, ∃ δ > 0, ∀ (y : ℝ → ℝ × ℝ) (τ : ℝ),
      IsIntegralCurveOn y
        (fun _ ↦ reducedField (reducedGrowth f g a b) (reducedRemoval a b D₀ D₁) D Sin)
        (Icc 0 τ) →
      ‖y 0 - E‖ < δ → ∀ t ∈ Icc 0 τ, ‖y t - E‖ < η)
    (hattr : ∃ δ > 0, ∀ y : ℝ → ℝ × ℝ,
      IsIntegralCurveOn y
        (fun _ ↦ reducedField (reducedGrowth f g a b) (reducedRemoval a b D₀ D₁) D Sin)
        (Ici 0) →
      ‖y 0 - E‖ < δ → Tendsto y atTop (𝓝 E))
    (hYE : Tendsto Y atTop (𝓝 E)) {z : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hz : ∀ᶠ ε in 𝓝[>] 0, IsIntegralCurveOn (z ε) (fun _ ↦ field f g D Sin D₀ D₁ a b ε)
      (Ici 0) ∧ z ε 0 = (S₀, u₀, v₀)) :
    TendstoUniformlyOn (fun ε t ↦ (z ε t).1) (fun t ↦ (Y t).1) (𝓝[>] 0) (Ici 0) ∧
      TendstoUniformlyOn (fun ε t ↦ (z ε t).2.1 + (z ε t).2.2) (fun t ↦ (Y t).2) (𝓝[>] 0)
        (Ici 0) ∧
      ∀ t₀, 0 < t₀ →
        TendstoUniformlyOn (fun ε t ↦ (z ε t).2.1)
          (fun t ↦ isolatedFraction a b (Y t).2 * (Y t).2) (𝓝[>] 0) (Ici t₀) ∧
        TendstoUniformlyOn (fun ε t ↦ (z ε t).2.2)
          (fun t ↦ (1 - isolatedFraction a b (Y t).2) * (Y t).2) (𝓝[>] 0) (Ici t₀)

end WantedExt.Biology.ChemostatFlocculationWanted
