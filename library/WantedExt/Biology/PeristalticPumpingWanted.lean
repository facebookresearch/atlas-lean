/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Peristaltic pumping against an adverse pressure gradient

One statement to prove: the pumping characteristic of a symmetric planar channel whose walls
$y = \pm h(s)$, with $h(s) = 1 - b \cos s$ and $0 \le b < 1$, carry a travelling wave, in the
inertia-free lubrication model written in the frame of the wave. For every wave-frame flux $q$,
the mean laboratory flux over a cycle is $\bar Q = 1 + q$, and the pressure rise over one
wavelength is $D = -3 \int_0^{2\pi} (q + h(s)) / h(s)^3 \, ds$. The line these two relations
trace in the $(\bar Q, D)$ plane meets the axes at $(0, D_0)$ and $(\bar Q_0, 0)$; both
intercepts are positive for $0 < b < 1$ and vanish for $b = 0$, and the points of the line with
$\bar Q > 0$ and $D > 0$ are exactly those with $0 < \bar Q < \bar Q_0$, equivalently with
$0 < D < D_0$.

## References

- K. Kalayeh, H. Xie, J. B. Fowlkes, B. S. Sack and W. W. Schultz, *Longitudinal wall motion
  during peristalsis and its effect on reflux*, J. Fluid Mech. 964 (2023), A30. It credits
  Shapiro, Jaffrin and Weinberg (1969) with the classical pressure–flux relation and the
  interpretation of its intercepts.
-/

@[expose] public section

namespace WantedExt.Biology.PeristalticPumpingWanted

/-- **Peristaltic pumping against an adverse pressure gradient.**

Fix real numbers $k > 0$, $b$ with $0 \le b < 1$, and $X$. Let $h(s) = 1 - b \cos s$ be the wall
half-height at phase $s$, let $T = 2\pi / k$ be the period, and, for real $Q$, let
$$D(Q) = -3 \int_0^{2\pi} \frac{Q - 1 + h(s)}{h(s)^3} \, ds$$
be the pressure rise on the pumping line. Set
$$D_0 = 3 \int_0^{2\pi} \frac{1 - h(s)}{h(s)^3} \, ds, \qquad
\bar Q_0 = \frac{\int_0^{2\pi} (1 - h(s)) / h(s)^3 \, ds}{\int_0^{2\pi} 1 / h(s)^3 \, ds}.$$

1. (Pumping characteristic.) Let $u \colon \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, the
   axial velocity relative to the wave, and $p \colon \mathbb{R} \to \mathbb{R}$, the pressure,
   satisfy: $u$ is continuous on $\{(s, y) : 0 \le y \le h(s)\}$; $u(s + 2\pi, y) = u(s, y)$
   whenever $0 \le y \le h(s)$; for every $s$, $y \mapsto u(s, y)$ is twice continuously
   differentiable on $[0, h(s)]$, derivatives at the endpoints being one-sided; $p$ is
   continuously differentiable on $\mathbb{R}$ and $p'(s + 2\pi) = p'(s)$ for all $s$; the
   axial balance $u_{yy}(s, y) = p'(s)$ holds for $0 < y < h(s)$; the symmetry condition says
   that the right derivative of $y \mapsto u(s, y)$ at $0$ (its derivative within $[0, h(s)]$)
   is $0$; no slip reads $u(s, h(s)) = -1$; and the flux $\int_0^{h(s)} u(s, y) \, dy$ equals
   the real number $q$ for every $s$. Then
   $$\frac1T \int_0^T \int_0^{h(k(X - t))} \bigl[1 + u(k(X - t), y)\bigr] \, dy \, dt = 1 + q,
   \qquad \int_0^{2\pi} p'(s) \, ds = -3 \int_0^{2\pi} \frac{q + h(s)}{h(s)^3} \, ds.$$
   Since $D(1 + q)$ is the right-hand side of the second identity, the mean flux $\bar Q$ and
   the pressure rise $D = \int_0^{2\pi} p'(s) \, ds$ lie on the line: $D = D(\bar Q)$.
2. (Intercepts.) $D(0) = D_0$, and $D(Q) = 0$ exactly when $Q = \bar Q_0$.
3. (Sign of the intercepts.) If $0 < b$, then $0 < D_0$ and $0 < \bar Q_0$.
4. (Pumping segment.) For every real $Q$, $0 < Q$ and $0 < D(Q)$ hold exactly when
   $0 < Q < \bar Q_0$, and exactly when $0 < D(Q) < D_0$. This holds for every $b$ with
   $0 \le b < 1$.
5. (No pumping without a wave.) If $b = 0$, then $D_0 = 0$, $\bar Q_0 = 0$, and no real $Q$ has
   both $0 < Q$ and $0 < D(Q)$.

Here $p'$ is `deriv p` and $u_{yy}$ is the second derivative of $y \mapsto u(s, y)$ at an
interior point. Parts 2 to 5 concern the line $Q \mapsto D(Q)$ only and assume nothing about
$u$ or $p$. Units make the mean half-height, the wave speed and the viscosity equal to one, and
pressure is scaled so that the balance reads $u_{yy} = p'$.

Source: K. Kalayeh, H. Xie, J. B. Fowlkes, B. S. Sack and W. W. Schultz, *Longitudinal wall
motion during peristalsis and its effect on reflux*, J. Fluid Mech. 964 (2023), A30 (§2.1–2.2,
(2.1)–(2.5) and (2.8)–(2.11), for the geometry, balance and flux convention; §2.3,
(2.13)–(2.16), for the pump law and the operating interval). Kalayeh et al. credit Shapiro,
Jaffrin and Weinberg (1969) with the classical pressure–flux relation and the interpretation of
its intercepts. Here the gap stays open, the integration variable is the phase $s$, and pressure
is scaled to the phase derivative.
-/
theorem_wanted peristaltic_pumping_against_adverse_pressure_gradient
    (k b X : ℝ) (hk : 0 < k) (hb₀ : 0 ≤ b) (hb₁ : b < 1) :
    let h : ℝ → ℝ := fun s => 1 - b * Real.cos s
    let T : ℝ := 2 * Real.pi / k
    let pressureRise : ℝ → ℝ := fun Q =>
      -3 * ∫ s in (0 : ℝ)..2 * Real.pi, (Q - 1 + h s) / h s ^ 3
    let D₀ : ℝ := 3 * ∫ s in (0 : ℝ)..2 * Real.pi, (1 - h s) / h s ^ 3
    let Q₀ : ℝ := (∫ s in (0 : ℝ)..2 * Real.pi, (1 - h s) / h s ^ 3) /
      ∫ s in (0 : ℝ)..2 * Real.pi, 1 / h s ^ 3
    (∀ (u : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (q : ℝ),
      ContinuousOn (Function.uncurry u) {z : ℝ × ℝ | 0 ≤ z.2 ∧ z.2 ≤ h z.1} →
      (∀ s y : ℝ, 0 ≤ y → y ≤ h s → u (s + 2 * Real.pi) y = u s y) →
      (∀ s : ℝ, ContDiffOn ℝ 2 (u s) (Set.Icc 0 (h s))) →
      ContDiff ℝ 1 p →
      (∀ s : ℝ, deriv p (s + 2 * Real.pi) = deriv p s) →
      (∀ s y : ℝ, 0 < y → y < h s → deriv (deriv (u s)) y = deriv p s) →
      (∀ s : ℝ, derivWithin (u s) (Set.Icc 0 (h s)) 0 = 0) →
      (∀ s : ℝ, u s (h s) = -1) →
      (∀ s : ℝ, ∫ y in (0 : ℝ)..h s, u s y = q) →
      1 / T * (∫ t in (0 : ℝ)..T, ∫ y in (0 : ℝ)..h (k * (X - t)), (1 + u (k * (X - t)) y))
          = 1 + q ∧
        (∫ s in (0 : ℝ)..2 * Real.pi, deriv p s) =
          -3 * ∫ s in (0 : ℝ)..2 * Real.pi, (q + h s) / h s ^ 3) ∧
    pressureRise 0 = D₀ ∧ (∀ Q : ℝ, pressureRise Q = 0 ↔ Q = Q₀) ∧
    (0 < b → 0 < D₀ ∧ 0 < Q₀) ∧
    (∀ Q : ℝ, (0 < Q ∧ 0 < pressureRise Q ↔ 0 < Q ∧ Q < Q₀) ∧
      (0 < Q ∧ 0 < pressureRise Q ↔ 0 < pressureRise Q ∧ pressureRise Q < D₀)) ∧
    (b = 0 → D₀ = 0 ∧ Q₀ = 0 ∧ ∀ Q : ℝ, ¬ (0 < Q ∧ 0 < pressureRise Q))

end WantedExt.Biology.PeristalticPumpingWanted
