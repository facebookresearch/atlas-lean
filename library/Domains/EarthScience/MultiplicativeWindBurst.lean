/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import MathlibExt.Probability.OrnsteinUhlenbeck

/-!
# Westerly wind bursts driven by multiplicative Ornstein–Uhlenbeck forcing

In a multiplicative wind-burst model of the recharge oscillator, one fluctuating wind stress
$\tau$ enters both ocean equations. Its random part is an Ornstein–Uhlenbeck process $\xi$,
driven by a standard real Brownian motion $W$, whose amplitude grows with the positive part of
the eastern Pacific temperature anomaly $T_e$. For a given continuous path of $\xi$, the
temperature anomaly and the western thermocline displacement $h_w$ solve ordinary differential
equations in time.
-/

public section

namespace Domains.EarthScience.MultiplicativeWindBurst

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **The multiplicative wind-burst model.** Time $t \ge 0$ is measured in months, the eastern
Pacific sea surface temperature anomaly $T_e$ in kelvins, and the western and eastern
thermocline displacements $h_w$ and $h_e$ in metres; the wind stress $\tau$ is a dimensionless
index, and the depth terms $a\tau$ and $d\tau$ use the scale of $h_w$ and $h_e$, with $d = 1$.
Take real decay rates $r$ and $\varepsilon$, coupling constants $b$ and $\gamma$, with one
$\gamma$ for either sign of $h_e$, and wind amplitude parameters $\nu_0$ and $\nu_1$. Let $W$ be a
standard real Brownian motion under $P$, let $c_1$ and $c_4$ be real, and let $\xi$ be the
pathwise solution of $d\xi = c_1 \xi\,dt + c_4\,dW$ along the path of $W$ at the sample point
$\omega$, with initial value $\xi(0) = \xi_0(\omega)$; the path of $W$ at $\omega$ is continuous,
so $\xi$ is continuous. A pair of paths $(T_e, h_w)$ solves the model at $\omega$ when, with

$$
\tau = b T_e + (\nu_0 + \nu_1 \max(0, T_e))\,\xi, \qquad h_e = h_w + d\tau,
$$

for every $t \ge 0$

$$
\dot T_e = -r (T_e - \gamma h_e), \qquad \dot h_w = -\varepsilon (h_w + a \tau),
$$

the dots being time derivatives within $t \ge 0$ for the given path of $\xi$. The temperature
factor multiplies the value of $\xi$, not a Brownian increment.

Source: introduced here, for all parameter values, of G. A. Gottwald, E. Tziperman and A. Fedorov,
*An improved noise model for representing westerly wind bursts in the recharge oscillator model of
ENSO*, Nonlinear Processes in Geophysics 33 (2026), 373–383, §§2.1–2.2, pp. 375–376, Eqs. (1)–(4),
(7)–(10); §3, case 1, p. 376; Appendix A, Table A1, first model column, p. 381, which is defined
there for $a, r, \varepsilon, b, \gamma, \nu_0, \nu_1 > 0$ and $c_1 < 0 < c_4$
(not read; unverified). -/
def IsSolution {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (ξ₀ : Ω → ℝ) (a b r ε γ ν₀ ν₁ c₁ c₄ : ℝ) (ω : Ω) (Te hw : ℝ → ℝ) : Prop :=
  let ξ : ℝ → ℝ := ouPathSolution (-c₁) c₄ (ξ₀ ω) (fun u => W (Real.toNNReal u) ω)
  let τ : ℝ → ℝ := fun t => b * Te t + (ν₀ + ν₁ * max 0 (Te t)) * ξ t
  let he : ℝ → ℝ := fun t => hw t + τ t
  IsBrownianReal W P ∧ Continuous (fun t => W t ω) ∧
    ∀ t, 0 ≤ t →
      HasDerivWithinAt Te (-r * (Te t - γ * he t)) (Set.Ici 0) t ∧
        HasDerivWithinAt hw (-ε * (hw t + a * τ t)) (Set.Ici 0) t

end Domains.EarthScience.MultiplicativeWindBurst
