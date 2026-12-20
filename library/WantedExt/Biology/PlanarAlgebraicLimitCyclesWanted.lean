/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.PolynomialNetworks.PlanarMassAction

/-!
# Algebraic limit cycles of planar mass-action systems

Two results on planar mass-action systems with algebraic limit cycles, each in the version of the
ATLAS roadmap page *Algebraic limit cycles in planar mass-action systems* and in the version of
Craciun and Erban:

* `ovalSystem_stableAlgebraicLimitCycles` (the page's version) and
  `ovalSystem_stableComponentAlgebraicLimitCycles` (Craciun and Erban's Theorem 3, limit-cycle
  part, which they prove through their Theorem 2): if the gradient of a polynomial `h` does not
  vanish on its zero set, then for every `ε > 0` each oval of the zero set lying in the open
  positive quadrant is the range of a stable algebraic limit cycle of the system
  `ẋ = -xyh ∂ₓh - εxy ∂ᵧh`, `ẏ = -xyh ∂ᵧh + εxy ∂ₓh`. The degree, the mass-action realisability
  and the cofactor stated in the same theorem are
  `PlanarMassAction.totalDegree_ovalSystem`, `PlanarMassAction.isMassActionRealisable_ovalSystem`
  and `PlanarMassAction.pderiv_mul_ovalSystem_add`.
* `exists_reversible_algebraicLimitCycles` (the page's version) and
  `exists_reversible_componentAlgebraicLimitCycles` (Craciun and Erban's Theorem 1): for every `N`
  some reversible network of order `4N + 2` with positive rate constants has a mass-action system
  with `N` algebraic limit cycles, and `W^a(4N + 2) ≥ N`.

The page's versions use `PlanarLimitCycles.IsAlgebraicLimitCycle`,
`PlanarMassAction.reversibleAlgebraicLimitCycleNumber` and every `N : ℕ`. Craciun and Erban's
versions use `PlanarLimitCycles.IsComponentAlgebraicLimitCycle`,
`PlanarMassAction.weaklyReversibleAlgebraicLimitCycleNumber`, nondegenerate networks and `N ≥ 1`;
their cycles are algebraic in the page's sense by
`PlanarLimitCycles.IsComponentAlgebraicLimitCycle.isAlgebraicLimitCycle`.

## References

* G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
  limit cycles*, arXiv:2406.05057v2 (2025).
-/

public section

namespace WantedExt.Biology.PlanarAlgebraicLimitCyclesWanted

open Set MvPolynomial MathlibExt.Analysis.ODE.PlanarLimitCycles
  MathlibExt.Dynamics.PolynomialNetworks.PlanarMassAction
  MathlibExt.Biology.Dynamics.ComplexBalanced

/-- **Ovals as stable algebraic limit cycles of a mass-action system.** Let $h$ be a real
polynomial in the two variables $x, y$ whose gradient
$(\partial h / \partial x, \partial h / \partial y)$ does not vanish at any point of its zero set
$Z = \{(x, y) \in \mathbb{R}^2 : h(x, y) = 0\}$. Let $N \in \mathbb{N}$, possibly $0$, and let
$C_1, \dots, C_N$ be pairwise distinct ovals of $Z$ contained in the open positive quadrant
$(0, \infty) \times (0, \infty)$, an oval of $Z$ being a connected component of $Z$ that is the
range of a map $\varphi : \mathbb{R} \to \mathbb{R}^2$ that is infinitely differentiable, is
injective on $[0, 1)$, and satisfies $\varphi(s + 1) = \varphi(s)$ and $\varphi'(s) \ne 0$ for
every real $s$. Then for every $\varepsilon > 0$ the planar system

$$\dot x = -x y\, h\, \frac{\partial h}{\partial x} - \varepsilon\, x y\,
\frac{\partial h}{\partial y}, \qquad \dot y = -x y\, h\, \frac{\partial h}{\partial y} +
\varepsilon\, x y\, \frac{\partial h}{\partial x}$$

admits, for each $i$, a stable algebraic limit cycle $\gamma_i$ in $\mathbb{R}^2$ whose range
$\gamma_i(\mathbb{R})$ is $C_i$, the $N$ cycles having pairwise distinct ranges. Here a limit cycle
of the system is a nonconstant periodic solution $\gamma : \mathbb{R} \to \mathbb{R}^2$ with an
open set containing $\gamma(\mathbb{R})$ such that every nonconstant periodic solution whose range
lies in that set has range $\gamma(\mathbb{R})$; it is algebraic if $\gamma(\mathbb{R})$ is
contained in the zero set of some nonzero real polynomial in $x, y$, and stable if, for some open
set $U$ containing $\gamma(\mathbb{R})$, every point of $U$ is the value $\eta(0)$ of some solution
$\eta$ for $t \ge 0$, and every solution $\eta$ for $t \ge 0$ with $\eta(0) \in U$ satisfies
$\operatorname{dist}(\eta(t), \gamma(\mathbb{R})) \to 0$ as $t \to \infty$.

Source: the ATLAS roadmap page *Algebraic limit cycles in planar mass-action systems*, which
credits G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and
non-algebraic limit cycles*, Journal of Mathematical Biology 90(6) (2025), 64,
Theorems 1–3 (not read; unverified). -/
public theorem_wanted ovalSystem_stableAlgebraicLimitCycles (h : MvPolynomial (Fin 2) ℝ)
    (hgrad : ∀ p : ℝ × ℝ, eval ![p.1, p.2] h = 0 →
      (eval ![p.1, p.2] (pderiv 0 h), eval ![p.1, p.2] (pderiv 1 h)) ≠ 0)
    {N : ℕ} (C : Fin N → Set (ℝ × ℝ))
    (hC : ∀ i, IsOval {p : ℝ × ℝ | eval ![p.1, p.2] h = 0} (C i))
    (hCinj : Function.Injective C) (hpos : ∀ i, C i ⊆ Ioi 0 ×ˢ Ioi 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : Fin N → ℝ → ℝ × ℝ,
      (∀ i, IsStableLimitCycle (polynomialField (ovalSystem h ε).1 (ovalSystem h ε).2) univ
          (γ i) ∧
        IsAlgebraicLimitCycle (polynomialField (ovalSystem h ε).1 (ovalSystem h ε).2) univ
          (γ i) ∧
        range (γ i) = C i) ∧
      Function.Injective fun i => range (γ i)

/-- **Ovals as stable algebraic limit cycles of a mass-action system (Craciun–Erban).** Let $h$ be
a real polynomial in the two variables $x, y$ whose gradient
$(\partial h / \partial x, \partial h / \partial y)$ does not vanish at any point of its zero set
$Z = \{(x, y) \in \mathbb{R}^2 : h(x, y) = 0\}$. Let $N \ge 1$ and let $C_1, \dots, C_N$ be
pairwise distinct ovals of $Z$ contained in the open positive quadrant
$(0, \infty) \times (0, \infty)$, an oval of $Z$ being a connected component of $Z$ that is the
range of a map $\varphi : \mathbb{R} \to \mathbb{R}^2$ that is infinitely differentiable, is
injective on $[0, 1)$, and satisfies $\varphi(s + 1) = \varphi(s)$ and $\varphi'(s) \ne 0$ for
every real $s$. Then for every $\varepsilon > 0$ the planar system

$$\dot x = -x y\, h\, \frac{\partial h}{\partial x} - \varepsilon\, x y\,
\frac{\partial h}{\partial y}, \qquad \dot y = -x y\, h\, \frac{\partial h}{\partial y} +
\varepsilon\, x y\, \frac{\partial h}{\partial x}$$

admits, for each $i$, a stable limit cycle $\gamma_i$ in $\mathbb{R}^2$ that is algebraic in the
sense of Craciun and Erban and whose range $\gamma_i(\mathbb{R})$ is $C_i$, the $N$ cycles having
pairwise distinct ranges. Here a limit cycle of the system is a nonconstant periodic solution
$\gamma : \mathbb{R} \to \mathbb{R}^2$ with an open set containing $\gamma(\mathbb{R})$ such that
every nonconstant periodic solution whose range lies in that set has range $\gamma(\mathbb{R})$;
it is algebraic in the sense of Craciun and Erban if $\gamma(\mathbb{R})$ is a connected component
of the zero set of some real polynomial in $x, y$, and stable if, for some open set $U$ containing
$\gamma(\mathbb{R})$, every point of $U$ is the value $\eta(0)$ of some solution $\eta$ for
$t \ge 0$, and every solution $\eta$ for $t \ge 0$ with $\eta(0) \in U$ satisfies
$\operatorname{dist}(\eta(t), \gamma(\mathbb{R})) \to 0$ as $t \to \infty$.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
limit cycles*, arXiv:2406.05057v2 (2025), Theorem 3, (5.12)–(5.14), p. 17, whose proof applies
Theorem 2 (pp. 15–16), by which each such oval is itself a stable algebraic limit cycle. The source
states it for $N \in \mathbb{N}$, its $\mathbb{N}$ starting at $1$ (it writes $\mathbb{N}_0$ for
the nonnegative integers, §2, p. 2). -/
public theorem_wanted ovalSystem_stableComponentAlgebraicLimitCycles (h : MvPolynomial (Fin 2) ℝ)
    (hgrad : ∀ p : ℝ × ℝ, eval ![p.1, p.2] h = 0 →
      (eval ![p.1, p.2] (pderiv 0 h), eval ![p.1, p.2] (pderiv 1 h)) ≠ 0)
    {N : ℕ} (hN : 0 < N) (C : Fin N → Set (ℝ × ℝ))
    (hC : ∀ i, IsOval {p : ℝ × ℝ | eval ![p.1, p.2] h = 0} (C i))
    (hCinj : Function.Injective C) (hpos : ∀ i, C i ⊆ Ioi 0 ×ˢ Ioi 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : Fin N → ℝ → ℝ × ℝ,
      (∀ i, IsStableLimitCycle (polynomialField (ovalSystem h ε).1 (ovalSystem h ε).2) univ
          (γ i) ∧
        IsComponentAlgebraicLimitCycle (polynomialField (ovalSystem h ε).1 (ovalSystem h ε).2)
          univ (γ i) ∧
        range (γ i) = C i) ∧
      Function.Injective fun i => range (γ i)

/-- **Reversible mass-action systems of order $4N + 2$ with $N$ algebraic limit cycles.** For every
$N \in \mathbb{N}$, possibly $0$, there are $m \in \mathbb{N}$, a reaction network on the two
species $X, Y$ with $m$ reactions $\alpha_r X + \beta_r Y \to \gamma_r X + \delta_r Y$ and rate
constants $k_r > 0$ such that the reverse of every reaction is a reaction and the order
$\max_r (\alpha_r + \beta_r)$ equals $4N + 2$, and the mass-action system
$\dot x = \sum_r k_r (\gamma_r - \alpha_r) x^{\alpha_r} y^{\beta_r}$,
$\dot y = \sum_r k_r (\delta_r - \beta_r) x^{\alpha_r} y^{\beta_r}$ admits algebraic limit cycles
$c_1, \dots, c_N$ in $\mathbb{R}^2$ with pairwise distinct ranges; and $W^a(4N + 2) \ge N$. Here
a limit cycle is a nonconstant periodic solution $c : \mathbb{R} \to \mathbb{R}^2$ with an open
set containing $c(\mathbb{R})$ such that every nonconstant periodic solution whose range lies in
that set has range $c(\mathbb{R})$, and it is algebraic if $c(\mathbb{R})$ is contained in the
zero set of some nonzero real polynomial in $x, y$; $W^a(n) \in \mathbb{N} \cup \{\infty\}$ is the
supremum of the numbers of algebraic limit cycles (counted by their ranges) of the mass-action
systems with positive rate constants of the reaction networks on $X, Y$ in which the reverse of
every reaction is a reaction and whose order is at most $n$.

Source: the ATLAS roadmap page *Algebraic limit cycles in planar mass-action systems*, which
credits G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and
non-algebraic limit cycles*, Journal of Mathematical Biology 90(6) (2025), 64,
Theorems 1–3 (not read; unverified). -/
public theorem_wanted exists_reversible_algebraicLimitCycles (N : ℕ) :
    (∃ (m : ℕ) (R : ReactionNetwork (Fin 2) (Fin m)) (k : Fin m → ℝ),
      (∀ r, 0 < k r) ∧ R.IsReversible ∧ R.order = 4 * N + 2 ∧
      ∃ γ : Fin N → ℝ → ℝ × ℝ, (∀ i, IsAlgebraicLimitCycle (R.planarField k) univ (γ i)) ∧
        Function.Injective fun i => range (γ i)) ∧
    (N : ℕ∞) ≤ reversibleAlgebraicLimitCycleNumber (4 * N + 2)

/-- **Reversible mass-action systems of order $4N + 2$ with $N$ algebraic limit cycles
(Craciun–Erban).** For every integer $N \ge 1$ there are $m \in \mathbb{N}$, a reaction network on
the two species $X, Y$ with $m$ reactions $\alpha_r X + \beta_r Y \to \gamma_r X + \delta_r Y$ and
rate constants $k_r > 0$ such that no two reactions have the same source and product, no reaction
has its product equal to its source, both species occur, the reverse of every reaction is a
reaction, the order $\max_r (\alpha_r + \beta_r)$ equals $4N + 2$, and the mass-action system
$\dot x = \sum_r k_r (\gamma_r - \alpha_r) x^{\alpha_r} y^{\beta_r}$,
$\dot y = \sum_r k_r (\delta_r - \beta_r) x^{\alpha_r} y^{\beta_r}$ admits limit cycles
$c_1, \dots, c_N$ in $\mathbb{R}^2$ with pairwise distinct ranges that are algebraic in the sense
of Craciun and Erban; and $W^a(4N + 2) \ge N$. Here a limit cycle is a nonconstant periodic
solution $c : \mathbb{R} \to \mathbb{R}^2$ with an open set containing $c(\mathbb{R})$ such that
every nonconstant periodic solution whose range lies in that set has range $c(\mathbb{R})$, and it
is algebraic in the sense of Craciun and Erban if $c(\mathbb{R})$ is a connected component of the
zero set of some real polynomial in $x, y$; $W^a(n) \in \mathbb{N} \cup \{\infty\}$ is the supremum
of the numbers of such limit cycles of such mass-action systems, over the networks as above,
without the reversibility and order conditions, in which every reaction lies on a directed cycle
of reactions and has at most $n$ molecules in its source and at most $n$ in its product, and over
positive rate constants.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
limit cycles*, arXiv:2406.05057v2 (2025), Theorem 1, §4.1, p. 13, which states it for every
$N \in \mathbb{N}$, its $\mathbb{N}$ starting at $1$ (it writes $\mathbb{N}_0$ for the nonnegative
integers, §2, p. 2). -/
public theorem_wanted exists_reversible_componentAlgebraicLimitCycles (N : ℕ) (hN : 0 < N) :
    (∃ (m : ℕ) (R : ReactionNetwork (Fin 2) (Fin m)) (k : Fin m → ℝ),
      R.IsNondegenerate ∧ (∀ r, 0 < k r) ∧ R.IsReversible ∧ R.order = 4 * N + 2 ∧
      ∃ γ : Fin N → ℝ → ℝ × ℝ,
        (∀ i, IsComponentAlgebraicLimitCycle (R.planarField k) univ (γ i)) ∧
        Function.Injective fun i => range (γ i)) ∧
    (N : ℕ∞) ≤ weaklyReversibleAlgebraicLimitCycleNumber (4 * N + 2)

end WantedExt.Biology.PlanarAlgebraicLimitCyclesWanted
