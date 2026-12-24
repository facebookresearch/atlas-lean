/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.QuasiChemicalMap
public import Domains.Biology.Ecology.ConsumerResourceInvasion
public import MathlibExt.Dynamics.QualitativeEquivalence
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Target statements on the quasi-chemical map

Target statements attributed to the source and not established here: uniform approximation of
solutions on finite time intervals and persistence of hyperbolic equilibria under the quasi-chemical
map, and polynomial systems qualitatively equivalent to robust continuously differentiable systems.

## References

* [T. Plesa, *Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3, Theorems 4.3
  and G.1) (not read; unverified)][plesa2025mappingv3]
* [T. Plesa, *Mapping dynamical systems into chemical reactions* (Nonlinear Dynamics 113(22) (2025),
  Theorems 4.3 and G.1) (not read; unverified)][plesa2025mapping]
-/

public section

open MvPolynomial Set Filter
open scoped Topology
open Domains.Biology.Ecology.ConsumerResourceInvasion (IsHyperbolic)
open MathlibExt.Dynamics

namespace Domains.Biology.Dynamics.QuasiChemicalMap

variable {N : ℕ}

/-- **Target statement: quasi-chemical solutions on finite time intervals.** This is a target
statement attributed to the source, not an established result. Let $f$ and $q$ be polynomial vector
fields on $\mathbb R^N$ (their components are real polynomials in $x_1, \dots, x_N$) and let
$T \in \mathbb R^N$ have $T_i > 0$ for every $i$. Suppose that for some $\mu_1 > 0$ and every
$\mu \in (0, \mu_1)$, every translated polynomial $q_i(x - T / \mu)$ is chemical in the coordinate
$i$: each of its terms with nonzero coefficient is nonnegative at every point $x$ with $x_i = 0$ and
$x_k \ge 0$ for every $k \ne i$. Let $t_0 > 0$ and let $y : \mathbb R \to \mathbb R^N$ solve
$\dot y = f(y)$ on $[0, t_0]$, with one-sided derivatives at the end points. The source states that
then for some $c > 0$ and $\mu_0 > 0$ and for every $\mu \in (0, \mu_0)$ the quasi-chemical system
$\dot x = g(x)$, where
$g_i(x) = q_i(x - T / \mu) + (\mu / T_i)\, x_i \,[f_i(x - T / \mu) - q_i(x - T / \mu)]$, has a
solution $x$ on $[0, t_0]$ with $x(0) = y(0) + T / \mu$, every other such solution agrees with $x$
on $[0, t_0]$, and $\|x(t) - (y(t) + T / \mu)\| \le c\, \mu$ in the sup norm for every
$t \in [0, t_0]$.

Source: [T. Plesa, *Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3,
Theorem 4.3(i), p. 12; the notation $O(\mu)$, p. 11) (not read; unverified)][plesa2025mappingv3];
[T. Plesa, *Mapping dynamical systems into chemical reactions* (Nonlinear Dynamics 113(22) (2025),
Theorem 4.3) (not read; unverified)][plesa2025mapping]. -/
theorem_wanted quasiChemicalMap_solution_approx {f q : Fin N → MvPolynomial (Fin N) ℝ}
    {T : Fin N → ℝ} (hT : ∀ i, 0 < T i)
    (hq : ∃ μ₁ > 0, ∀ μ ∈ Ioo 0 μ₁,
      IsChemical fun i => aeval (fun k => X k + C (-(T k / μ))) (q i))
    {t₀ : ℝ} (ht₀ : 0 < t₀) {y : ℝ → Fin N → ℝ}
    (hy : IsIntegralCurveOn y (fun _ x i => eval x (f i)) (Icc 0 t₀)) :
    ∃ c > 0, ∃ μ₀ > 0, ∀ μ ∈ Ioo 0 μ₀, ∃ x : ℝ → Fin N → ℝ, x 0 = y 0 + μ⁻¹ • T ∧
      IsIntegralCurveOn x (fun _ z i => eval z (quasiChemicalMap f q T μ i)) (Icc 0 t₀) ∧
      (∀ x' : ℝ → Fin N → ℝ, x' 0 = y 0 + μ⁻¹ • T →
        IsIntegralCurveOn x' (fun _ z i => eval z (quasiChemicalMap f q T μ i)) (Icc 0 t₀) →
          EqOn x' x (Icc 0 t₀)) ∧
      ∀ t ∈ Icc 0 t₀, ‖x t - (y t + μ⁻¹ • T)‖ ≤ c * μ

/-- **Target statement: hyperbolic equilibria under the quasi-chemical map.** This is a target
statement attributed to the source, not an established result. Let $f$ and $q$ be polynomial vector
fields on $\mathbb R^N$ (their components are real polynomials in $x_1, \dots, x_N$) and let
$T \in \mathbb R^N$ have $T_i > 0$ for every $i$. Suppose that for some $\mu_1 > 0$ and every
$\mu \in (0, \mu_1)$, every translated polynomial $q_i(x - T / \mu)$ is chemical in the coordinate
$i$: each of its terms with nonzero coefficient is nonnegative at every point $x$ with $x_i = 0$ and
$x_k \ge 0$ for every $k \ne i$. Take a hyperbolic equilibrium $y^*$ of $\dot y = f(y)$:
$f(y^*) = 0$, and no complex eigenvalue of the Jacobian matrix
$(\partial f_i / \partial y_j (y^*))_{i, j}$ has zero real part. For $\mu > 0$ write $g^\mu$ for the
quasi-chemical field with components
$g^\mu_i(x) = q_i(x - T / \mu) + (\mu / T_i)\, x_i \,[f_i(x - T / \mu) - q_i(x - T / \mu)]$. The
source states that then there are $c > 0$, $\mu_0 > 0$, points $x^*(\mu) \in \mathbb R^N$, complex
numbers $\lambda_1, \dots, \lambda_N$ listing the eigenvalues of the Jacobian matrix of $f$ at $y^*$
with their algebraic multiplicities, and complex numbers $\lambda_1(\mu), \dots, \lambda_N(\mu)$
with $\lambda_i(\mu) \to \lambda_i$ as $\mu \to 0^+$ for every $i$, and the following hold for every
$\mu \in (0, \mu_0)$.

* Some neighbourhood $U$ of $y^* + T / \mu$ contains $x^*(\mu)$, and $x^*(\mu)$ is the only point
  of $U$ that is a hyperbolic equilibrium of $\dot x = g^\mu(x)$ ($g^\mu$ vanishes there and no
  complex eigenvalue of its Jacobian matrix there has zero real part).
* $\|x^*(\mu) - (y^* + T / \mu)\| \le c\, \mu$ in the sup norm.
* For some neighbourhoods $U'$ of $x^*(\mu)$ and $V$ of $y^*$, the system $\dot x = g^\mu(x)$ in
  $U'$ is qualitatively equivalent to $\dot y = f(y)$ in $V$: some homeomorphism of $U'$ onto
  $V$ and its inverse carry the solution curves of each system on any interval $I$, after a
  strictly increasing change of time from $I$ onto an interval, onto solution curves of the
  other system, derivatives being taken within the time intervals.
* $\lambda_1(\mu), \dots, \lambda_N(\mu)$ list the eigenvalues of the Jacobian matrix of $g^\mu$
  at $x^*(\mu)$ with their algebraic multiplicities.

Source: [T. Plesa, *Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3,
Theorem 4.3(ii), p. 12; the eigenvalues of an equilibrium, p. 21; Definition A.3, p. 22)
(not read; unverified)][plesa2025mappingv3]; [T. Plesa, *Mapping dynamical systems into chemical
reactions* (Nonlinear Dynamics 113(22) (2025), Theorem 4.3)
(not read; unverified)][plesa2025mapping]. -/
theorem_wanted quasiChemicalMap_hyperbolic_equilibrium {f q : Fin N → MvPolynomial (Fin N) ℝ}
    {T : Fin N → ℝ} (hT : ∀ i, 0 < T i)
    (hq : ∃ μ₁ > 0, ∀ μ ∈ Ioo 0 μ₁,
      IsChemical fun i => aeval (fun k => X k + C (-(T k / μ))) (q i))
    {y₀ : Fin N → ℝ} (hy₀ : ∀ i, eval y₀ (f i) = 0)
    (hyp : IsHyperbolic (fun y i => eval y (f i)) y₀) :
    ∃ c > 0, ∃ μ₀ > 0, ∃ xs : ℝ → Fin N → ℝ, ∃ Λ : ℝ → Fin N → ℂ, ∃ Λ₀ : Fin N → ℂ,
      Multiset.map Λ₀ Finset.univ.val = (Matrix.charpoly (Matrix.of fun i j =>
        ((fderiv ℝ (fun y i => eval y (f i)) y₀ (Pi.single j 1) i : ℝ) : ℂ))).roots ∧
      (∀ i, Tendsto (fun μ => Λ μ i) (𝓝[>] 0) (𝓝 (Λ₀ i))) ∧
      ∀ μ ∈ Ioo 0 μ₀,
        (∃ U ∈ 𝓝 (y₀ + μ⁻¹ • T), xs μ ∈ U ∧
          ((∀ i, eval (xs μ) (quasiChemicalMap f q T μ i) = 0) ∧
            IsHyperbolic (fun x i => eval x (quasiChemicalMap f q T μ i)) (xs μ)) ∧
          ∀ x ∈ U, (∀ i, eval x (quasiChemicalMap f q T μ i) = 0) →
            IsHyperbolic (fun x i => eval x (quasiChemicalMap f q T μ i)) x → x = xs μ) ∧
        ‖xs μ - (y₀ + μ⁻¹ • T)‖ ≤ c * μ ∧
        (∃ U' ∈ 𝓝 (xs μ), ∃ V ∈ 𝓝 y₀, QualitativelyEquivalent
          (fun x i => eval x (quasiChemicalMap f q T μ i)) U' (fun y i => eval y (f i)) V) ∧
        Multiset.map (Λ μ) Finset.univ.val = (Matrix.charpoly (Matrix.of fun i j =>
          ((fderiv ℝ (fun x i => eval x (quasiChemicalMap f q T μ i)) (xs μ) (Pi.single j 1) i :
            ℝ) : ℂ))).roots

/-- **Target statement: polynomial models of robust systems.** This is a target statement attributed
to the source, not an established result. Let $h : \mathbb R^N \to \mathbb R^N$ be continuously
differentiable and not polynomial: there are no real polynomials $f_1, \dots, f_N$ in
$y_1, \dots, y_N$ with $h(y) = (f_1(y), \dots, f_N(y))$ for every $y$. Let $K \subseteq \mathbb R^N$
be compact and let $\dot y = h(y)$ be robust on $K$: for every
$F : \mathbb R^N \times \mathbb R \to \mathbb R^N$ continuously differentiable on
$\mathbb R^N \times [0, \infty)$ with $F(z, 0) = 0$ for all $z$, for some $\mu_0 > 0$ and every
$\mu \in (0, \mu_0)$ the systems $\dot z = h(z) + F(z, \mu)$ and $\dot y = h(y)$, both in $K$, are
qualitatively equivalent. The source states that then some polynomial vector field $f$ on
$\mathbb R^N$ makes $\dot y = f(y)$ in $K$ qualitatively equivalent to $\dot y = h(y)$ in $K$. Here
two systems in $K$ are qualitatively equivalent when some homeomorphism of $K$ onto itself and its
inverse carry the solution curves of each system on any interval $I$, after a strictly increasing
change of time from $I$ onto an interval, onto solution curves of the other system, derivatives
being taken within the time intervals.

Source: [T. Plesa, *Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3,
Theorem G.1, p. 29) (not read; unverified)][plesa2025mappingv3]; [T. Plesa, *Mapping dynamical
systems into chemical reactions* (Nonlinear Dynamics 113(22) (2025), Theorem G.1)
(not read; unverified)][plesa2025mapping]. -/
theorem_wanted exists_polynomial_qualitativelyEquivalent_of_isRobust
    {h : (Fin N → ℝ) → Fin N → ℝ} (hh : ContDiff ℝ 1 h)
    (hpoly : ¬ ∃ g : Fin N → MvPolynomial (Fin N) ℝ, ∀ y, h y = fun i => eval y (g i))
    {K : Set (Fin N → ℝ)} (hK : IsCompact K) (hrob : IsRobust h K) :
    ∃ f : Fin N → MvPolynomial (Fin N) ℝ,
      QualitativelyEquivalent (fun y i => eval y (f i)) K h K

end Domains.Biology.Dynamics.QuasiChemicalMap
