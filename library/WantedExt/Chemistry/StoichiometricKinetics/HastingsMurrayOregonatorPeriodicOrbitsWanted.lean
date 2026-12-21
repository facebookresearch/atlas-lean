/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Hastings–Murray existence theorem for periodic oscillations in the Oregonator

The dimensionless Field–Noyes (Oregonator) model of the Belousov–Zhabotinsky reaction is

$$\dot x = s\,(y - xy + x - qx^2), \qquad \dot y = \frac{fz - y - xy}{s}, \qquad
  \dot z = w\,(x - z),$$

with parameters $s, w, f > 0$ and $0 < q < 1$, where $x$, $y$ and $z$ are the scaled
concentrations of bromous acid, bromide and the oxidized catalyst. It has the positively
invariant box

$$B = [1, q^{-1}] \times \Bigl[\frac{fq}{1 + q}, \frac{f}{2q}\Bigr] \times [1, q^{-1}]$$

and a unique equilibrium $p$ in the open positive octant, which lies in $B$. Hastings and Murray
proved that for all $s, w, f > 0$ there is $q_0(s, w, f) \in (0, 1)$ such that for $0 < q < q_0$,
whenever the Jacobian at $p$ has one negative real eigenvalue and two eigenvalues with positive
real part, the system has a nonconstant periodic solution contained in $B$. Neither uniqueness
nor stability of the periodic solution is claimed.

Source: B. W. Wilkes, *Mathematical models of chemical reactions illustrating Hopf bifurcations and
oscillatory behaviour: A. The Belousov–Zhabotinski reaction. B. An enzyme-catalysed reaction known
as the S-A system*, MSc thesis, University of New England, 1996, §2.1, system (5), §2.2, (6)–(9),
§2.5, §3.1 and §3.3, an expanded account of S. P. Hastings and J. D. Murray, *The existence of
oscillatory solutions in the Field–Noyes model for the Belousov–Zhabotinskii reaction*, SIAM Journal
on Applied Mathematics 28 (1975), no. 3, 678–688 (not read; unverified); and R. Katz, G. Giordano
and M. Margaliot, *Convergence to periodic orbits in 3-dimensional strongly 2-cooperative systems*,
arXiv:2407.00461v2 (2025), §4.2, (21), the box and (22).
-/

@[expose] public section

namespace WantedExt.Chemistry.StoichiometricKinetics

/-- **The Oregonator box and its equilibrium.** Let $s, w, f > 0$ and $0 < q < 1$, and let
$F(x, y, z) = \bigl(s(y - xy + x - qx^2),\ (fz - y - xy)/s,\ w(x - z)\bigr)$ and
$B = [1, q^{-1}] \times [fq/(1 + q), f/(2q)] \times [1, q^{-1}]$. Then:

- $B$ is positively invariant: every $u : \mathbb R \to \mathbb R^3$ that, at every $t \ge 0$,
  has right derivative (within $[0, \infty)$) equal to $F(u(t))$ and starts in $B$ stays in $B$
  for all $t \ge 0$;
- a point $p = (x, y, z)$ with $x, y, z > 0$ is an equilibrium, $F(p) = 0$, if and only if
  $z = x$, $y = fx/(1 + x)$ and $qx^2 + (f + q - 1)x - (1 + f) = 0$;
- there is exactly one equilibrium with all three coordinates positive, and it lies in $B$.

Source: B. W. Wilkes, *Mathematical models of chemical reactions illustrating Hopf bifurcations and
oscillatory behaviour: A. The Belousov–Zhabotinski reaction. B. An enzyme-catalysed reaction known
as the S-A system*, MSc thesis, University of New England, 1996, §2.2, (6)–(9), for the equilibria,
and §3.1, which checks the box face by face for $0 < q < 1$, an expanded account of S. P. Hastings
and J. D. Murray, *The existence of oscillatory solutions in the Field–Noyes model for the
Belousov–Zhabotinskii reaction*, SIAM Journal on Applied Mathematics 28 (1975), no. 3, 678–688 (not
read; unverified); and R. Katz, G. Giordano and M. Margaliot, *Convergence to periodic orbits in
3-dimensional strongly 2-cooperative systems*, arXiv:2407.00461v2 (2025), §4.2, (21), the box and
(22), which state for small $q$ that the box is invariant and contains the positive equilibrium. The
sources do not state these facts together as a separate theorem. -/
public theorem_wanted oregonator_box_invariant_and_unique_equilibrium (s w f q : ℝ) :
    let F : (Fin 3 → ℝ) → Fin 3 → ℝ := fun u ↦
      ![s * (u 1 - u 0 * u 1 + u 0 - q * u 0 ^ 2), (f * u 2 - u 1 - u 0 * u 1) / s,
        w * (u 0 - u 2)]
    let B : Set (Fin 3 → ℝ) := {u | 1 ≤ u 0 ∧ u 0 ≤ q⁻¹ ∧ f * q / (1 + q) ≤ u 1 ∧
      u 1 ≤ f / (2 * q) ∧ 1 ≤ u 2 ∧ u 2 ≤ q⁻¹}
    0 < s → 0 < w → 0 < f → 0 < q → q < 1 →
      (∀ u : ℝ → Fin 3 → ℝ,
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (F (u t)) (Set.Ici (0 : ℝ)) t) →
          u 0 ∈ B → ∀ t : ℝ, 0 ≤ t → u t ∈ B) ∧
      (∀ p : Fin 3 → ℝ, (∀ i, 0 < p i) →
        (F p = 0 ↔
          p 2 = p 0 ∧ p 1 = f * p 0 / (1 + p 0) ∧
            q * p 0 ^ 2 + (f + q - 1) * p 0 - (1 + f) = 0)) ∧
      ∃ p : Fin 3 → ℝ, ((∀ i, 0 < p i) ∧ F p = 0) ∧ p ∈ B ∧
        ∀ p' : Fin 3 → ℝ, (∀ i, 0 < p' i) → F p' = 0 → p' = p

/-- **Hastings–Murray periodic orbits in the Oregonator.** For all $s, w, f > 0$ there is
$q_0 \in (0, 1)$ such that for every $q \in (0, q_0)$ the following holds, with $F$ and $B$ as in
the statement on the box. Let $p \in (0, \infty)^3$ satisfy $F(p) = 0$ and let $J$ be the
Jacobian of $F$ at $p$: its entry $(i, k)$ is the derivative at $p_k$ of $t \mapsto F_i(p)$ with
the coordinate $p_k$ replaced by $t$. If the characteristic polynomial of $J$ factors over
$\mathbb C$ as $(\lambda - \mu_1)(\lambda - \mu_2)(\lambda - \mu_3)$ with $\mu_1$ real and
negative and $\operatorname{Re} \mu_2 > 0$, $\operatorname{Re} \mu_3 > 0$, then there is a
differentiable $u : \mathbb R \to \mathbb R^3$ with $\dot u(t) = F(u(t))$ for every real $t$
that is periodic with some period $T > 0$, is not constant, and has $u(t) \in B$ for every real
$t$.

Source: B. W. Wilkes, *Mathematical models of chemical reactions illustrating Hopf bifurcations and
oscillatory behaviour: A. The Belousov–Zhabotinski reaction. B. An enzyme-catalysed reaction known
as the S-A system*, MSc thesis, University of New England, 1996, §2.5 and §3.3, an expanded account
of S. P. Hastings and J. D. Murray, *The existence of oscillatory solutions in the Field–Noyes model
for the Belousov–Zhabotinskii reaction*, SIAM Journal on Applied Mathematics 28 (1975), no. 3,
678–688 (not read; unverified). The source proves a periodic solution in $B$ when the Jacobian at
the equilibrium has one negative eigenvalue and two eigenvalues with positive real part, which it
treats as a complex-conjugate pair, assuming $q \ll 1$; it gives no explicit threshold $q_0$. -/
public theorem_wanted oregonator_periodic_orbit_exists :
    ∀ s w f : ℝ, 0 < s → 0 < w → 0 < f →
      ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, 0 < q → q < q₀ →
        let F : (Fin 3 → ℝ) → Fin 3 → ℝ := fun u ↦
          ![s * (u 1 - u 0 * u 1 + u 0 - q * u 0 ^ 2), (f * u 2 - u 1 - u 0 * u 1) / s,
            w * (u 0 - u 2)]
        let B : Set (Fin 3 → ℝ) := {u | 1 ≤ u 0 ∧ u 0 ≤ q⁻¹ ∧ f * q / (1 + q) ≤ u 1 ∧
          u 1 ≤ f / (2 * q) ∧ 1 ≤ u 2 ∧ u 2 ≤ q⁻¹}
        ∀ p : Fin 3 → ℝ, (∀ i, 0 < p i) → F p = 0 →
          ∀ J : Matrix (Fin 3) (Fin 3) ℝ,
            (∀ i k : Fin 3, HasDerivAt (fun t : ℝ ↦ F (Function.update p k t) i) (J i k) (p k)) →
            (∃ μ₁ μ₂ μ₃ : ℂ, J.charpoly.map (algebraMap ℝ ℂ) =
                (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) *
                  (Polynomial.X - Polynomial.C μ₃) ∧
              μ₁.im = 0 ∧ μ₁.re < 0 ∧ 0 < μ₂.re ∧ 0 < μ₃.re) →
            ∃ u : ℝ → Fin 3 → ℝ, (∀ t : ℝ, HasDerivAt u (F (u t)) t) ∧
              (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, u (t + T) = u t) ∧
              (∃ t₁ t₂ : ℝ, u t₁ ≠ u t₂) ∧
              ∀ t : ℝ, u t ∈ B

end WantedExt.Chemistry.StoichiometricKinetics
