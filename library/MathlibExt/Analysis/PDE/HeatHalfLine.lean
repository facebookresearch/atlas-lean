/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Classical heat flow on the positive half-line

As in `HeatKernel.heatSolution` and `HeatKernel.heatDuhamel`, the field and source take
**time first**. The two traces describe the same field; a boundary problem prescribes
one of them, not two independent inputs.

The page's classical setting includes continuity of both traces and integrability of `q` on
`(0,T)` for every finite `T > 0`. Ivrii supplies the equation, initial datum, trace identities
and growth condition; the definition below gives the exact locators.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace MathlibExt.Analysis.PDE

/-- **Heat data at the left end of a half-line.** For real diffusivity $k > 0$, temperature
$u(t,x)$ and source $f(t,x)$, the derivatives $u_t,u_x,u_{xx}$ exist and are jointly
continuous for $t,x > 0$, where $u_t-ku_{xx}=f$. At each $x > 0$, the initial value
$u(0,x)=g(x)$ is also the limit as $t$ decreases to zero.

For $t > 0$ the Dirichlet trace $p(t)=u(t,0)$ and the Neumann trace $q(t)$ are continuous.
Both are recorded for $u$, but only one is prescribed in each boundary problem.
Here $q(t)$ is the right derivative of $x \mapsto u(t,x)$ at zero, not the outward derivative,
and $q$ is Lebesgue integrable on $(0,T)$ for every finite $T > 0$. No compatibility at the
corner is required. For every $\varepsilon > 0$ a finite constant $C$ bounds both $|g(x)|$
and $|u(t,x)|$ by $C e^{\varepsilon x^2}$ for all $x \ge 0$ and all $t > 0$.

The regularity and pointwise convergence specify the classical setting used here. The
following source supplies the equation, the data and the growth condition.

Source: [V. Ivrii, *Partial Differential Equations* (APM346, snapshot of 7 June 2021,
(1.B.3), p. 22; §§3.2.1–3.2.3, (3.2.1)–(3.2.3), pp. 106–107, (3.2.11)–(3.2.13), p. 108,
Remark 3.2.1(d), p. 109, and (3.2.16), p. 110)][ivrii2021pde]. -/
def IsHalfLineHeatSolution (k : ℝ) (f : ℝ → ℝ → ℝ) (g p q : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  0 < k ∧
  (∀ t > 0, ∀ x > 0,
    DifferentiableAt ℝ (fun s => u s x) t ∧
    DifferentiableAt ℝ (u t) x ∧
    DifferentiableAt ℝ (deriv (u t)) x ∧
    deriv (fun s => u s x) t - k * deriv (deriv (u t)) x = f t x) ∧
  ContinuousOn (fun z : ℝ × ℝ => deriv (fun s => u s z.2) z.1) (Ioi 0 ×ˢ Ioi 0) ∧
  ContinuousOn (fun z : ℝ × ℝ => deriv (u z.1) z.2) (Ioi 0 ×ˢ Ioi 0) ∧
  ContinuousOn (fun z : ℝ × ℝ => deriv (deriv (u z.1)) z.2) (Ioi 0 ×ˢ Ioi 0) ∧
  (∀ x > 0, u 0 x = g x ∧ Tendsto (fun t => u t x) (𝓝[>] 0) (𝓝 (g x))) ∧
  (∀ t > 0, u t 0 = p t ∧ HasDerivWithinAt (u t) (q t) (Ioi 0) 0) ∧
  ContinuousOn p (Ioi 0) ∧ ContinuousOn q (Ioi 0) ∧
  (∀ T > 0, IntegrableOn q (Ioo 0 T)) ∧
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ x ≥ 0,
    |g x| ≤ C * Real.exp (ε * x ^ 2) ∧ ∀ t > 0, |u t x| ≤ C * Real.exp (ε * x ^ 2)

end MathlibExt.Analysis.PDE
