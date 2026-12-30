/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ComplexBalanced
public import Domains.Biology.Dynamics.ReversibleMassAction
public import Domains.Biology.Dynamics.SiphonPersistence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Laplacian form and convergence of detailed-balanced mass-action networks

A reaction network `N : ReactionNetwork S ρ` with finitely many species and reactions is read as
a network of reversible reactions `src j ⇌ prod j` with forward rate constants `kf` and reverse
rate constants `kr`, all nonnegative and, for each reaction, not both zero, as the source assumes
throughout (§3.1) (not read; unverified). Its mass-action dynamics is `ẋ = S v(x)`, with `S` the
stoichiometric matrix, whose column `j` is `prod j - src j`, and `v` the net rates, and a
thermodynamic equilibrium is a positive `x*` with `v(x*) = 0`. Each statement here except
`exists_forward_solution_of_isThermodynamicEquilibrium` is a statement of van der Schaft, Rao and
Jayawardhana (§§3–4) (not read; unverified):

* `exists_iff_and_setOf_isThermodynamicEquilibrium_eq`: a thermodynamic equilibrium exists iff
  all rate constants are positive and `Ln(K^eq) ∈ im Sᵀ` (Wegscheider conditions), and the
  thermodynamic equilibria are then the positive `x` with `Sᵀ Ln x = Sᵀ Ln x*`;
* `laplacianForm_of_isThermodynamicEquilibrium`: the balanced reaction constants
  `κⱼ(x*) = kf j (x*)^{src j}` are positive, `S v(x) = -Z B 𝒦(x*) Bᵀ Exp(Zᵀ Ln(x / x*))` for
  positive `x`, and for a connected complex graph another thermodynamic equilibrium rescales `𝒦`
  by a positive constant (that `B 𝒦(x*) Bᵀ` is symmetric is the proved
  `transpose_incidenceMatrix_mul_diagonal_mul_transpose`);
* `positiveEquilibria_eq_and_existsUnique_of_isThermodynamicEquilibrium`: the positive
  equilibria are the positive `x` with `Sᵀ Ln x = Sᵀ Ln x*`, and each positive stoichiometric
  compatibility class contains exactly one of them;
* `exists_forward_solution_of_isThermodynamicEquilibrium`: from every positive initial state there
  is a solution on `[0, ∞)`;
* `tendsto_infDist_of_isThermodynamicEquilibrium`: every solution on `[0, ∞)` with positive
  initial value converges to that set.

## Implementation notes

`Z`, `B`, `v` and thermodynamic equilibria are the definitions of
`Domains.Biology.Dynamics.ReversibleMassAction`; the stoichiometric matrix `S` is
`Matrix.of (stoich N)`, with `stoich` of `Domains.Biology.Dynamics.SiphonPersistence`; the
balanced reaction constants of the source (§3.2.2, (19)) (not read; unverified) are the forward
mass-action rates `ReactionNetwork.rate kf xstar`; the complex graph's connectivity is that of
`ReactionNetwork.linkageGraph`; the stoichiometric compatibility classes use
`ReactionNetwork.stoichiometricSubspace`, the span of the reaction vectors (the image of `S`).

## References

* [A. van der Schaft, S. Rao and B. Jayawardhana, *On the mathematical structure of balanced
  chemical reaction networks governed by mass action kinetics* (§§3–4)][vanderschaft2011balanced]
  (not read; unverified)
-/

public section

namespace WantedExt.Biology.DetailedBalancedLaplacianWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced Domains.Biology.Dynamics.ReversibleMassAction
open WantedExt.Biology.Biophysics.SiphonPersistenceWanted
open Matrix Filter Topology

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

/-- **Wegscheider conditions for detailed balance.** Consider a reaction network on a finite set
$\Sigma$ of species with finitely many reactions $j \in R$, each read as the reversible reaction
$\mathrm{src}_j \rightleftharpoons \mathrm{prod}_j$ between complexes
$\mathrm{src}_j, \mathrm{prod}_j \in \mathbb N^\Sigma$, with forward and reverse rate constants
$k^{\mathrm{forw}}_j \ge 0$ and $k^{\mathrm{rev}}_j \ge 0$, not both zero for any $j$. Let $S$ be
the $\Sigma \times R$ stoichiometric matrix, whose column $j$ is
$\mathrm{prod}_j - \mathrm{src}_j$, and write $x^y = \prod_{s \in \Sigma} x_s^{y_s}$. A
thermodynamic equilibrium is an $x^* \in \mathbb R^\Sigma$ with all coordinates positive and
$k^{\mathrm{forw}}_j (x^*)^{\mathrm{src}_j} = k^{\mathrm{rev}}_j (x^*)^{\mathrm{prod}_j}$ for every
$j$. Let $K^{\mathrm{eq}}_j = k^{\mathrm{forw}}_j / k^{\mathrm{rev}}_j$, and let $\mathrm{Ln}$ take
the natural logarithm of each coordinate. Van der Schaft, Rao and Jayawardhana state that:

1. a thermodynamic equilibrium exists if and only if $k^{\mathrm{forw}}_j > 0$ and
   $k^{\mathrm{rev}}_j > 0$ for every $j$ and $\mathrm{Ln}(K^{\mathrm{eq}})$ lies in the image of
   $S^\top$ (the Wegscheider conditions);
2. if $x^*$ is a thermodynamic equilibrium, then the thermodynamic equilibria are exactly the
   $x \in \mathbb R^\Sigma$ with all coordinates positive and
   $S^\top \mathrm{Ln}(x) = S^\top \mathrm{Ln}(x^*)$.

Source: [A. van der Schaft, S. Rao and B. Jayawardhana, *On the mathematical structure of balanced
chemical reaction networks governed by mass action kinetics* (§3.1 for the assumption on the rate
constants; Propositions 3.2 and 3.3)][vanderschaft2011balanced] (not read; unverified). -/
theorem_wanted exists_iff_and_setOf_isThermodynamicEquilibrium_eq [Finite ρ]
    -- This statement does not use the section's `[Fintype ρ]`, which is therefore left out of it;
    -- `[Finite ρ]` keeps the reactions finitely many.
    (N : ReactionNetwork S ρ) (kf kr : ρ → ℝ)
    (hk : ∀ j, 0 ≤ kf j ∧ 0 ≤ kr j ∧ (kf j ≠ 0 ∨ kr j ≠ 0)) :
    ((∃ xstar, IsThermodynamicEquilibrium N kf kr xstar) ↔
        (∀ j, 0 < kf j ∧ 0 < kr j) ∧
          (fun j => Real.log (kf j / kr j)) ∈
            LinearMap.range (Matrix.of (stoich N))ᵀ.mulVecLin) ∧
      ∀ xstar, IsThermodynamicEquilibrium N kf kr xstar →
        {x | IsThermodynamicEquilibrium N kf kr x} =
          {x | (∀ s, 0 < x s) ∧
            (Matrix.of (stoich N))ᵀ *ᵥ (fun s => Real.log (x s)) =
              (Matrix.of (stoich N))ᵀ *ᵥ (fun s => Real.log (xstar s))}

/-- **Laplacian form of a detailed-balanced mass-action network.** Consider a reaction network on
a finite set $\Sigma$ of species with finitely many reactions $j \in R$, each read as the
reversible reaction $\mathrm{src}_j \rightleftharpoons \mathrm{prod}_j$ between complexes
$\mathrm{src}_j, \mathrm{prod}_j \in \mathbb N^\Sigma$, with forward and reverse rate constants
$k^{\mathrm{forw}}_j \ge 0$ and $k^{\mathrm{rev}}_j \ge 0$, not both zero for any $j$. Write
$x^y = \prod_{s \in \Sigma} x_s^{y_s}$, and let $x^*$ be a thermodynamic equilibrium: all
coordinates of $x^*$ are positive and
$k^{\mathrm{forw}}_j (x^*)^{\mathrm{src}_j} = k^{\mathrm{rev}}_j (x^*)^{\mathrm{prod}_j}$ for every
$j$. Let $Z$ be the complex-stoichiometric matrix, whose column at a complex $y$ (a vector that
occurs as some $\mathrm{src}_j$ or $\mathrm{prod}_j$) is $y$; let $B$ be the incidence matrix of
the complex graph, whose column $j$ is $+1$ at $\mathrm{prod}_j$, $-1$ at $\mathrm{src}_j$ and $0$
at the other complexes (the zero column if $\mathrm{src}_j = \mathrm{prod}_j$); and let $S$ be the
stoichiometric matrix, whose column $j$ is $\mathrm{prod}_j - \mathrm{src}_j$. Let
$v_j(x) = k^{\mathrm{forw}}_j x^{\mathrm{src}_j} - k^{\mathrm{rev}}_j x^{\mathrm{prod}_j}$ be the
net rates, $\kappa_j(x^*) = k^{\mathrm{forw}}_j (x^*)^{\mathrm{src}_j}$ the balanced reaction
constants and $\mathcal K(x^*) = \mathrm{diag}(\kappa_j(x^*))$. Let $\mathrm{Ln}$ and
$\mathrm{Exp}$ take the natural logarithm and the exponential of each coordinate, and let
$x / x^*$ be the coordinatewise quotient. Van der Schaft, Rao and Jayawardhana state that
$\kappa_j(x^*) > 0$ for every $j$, and that for every $x \in \mathbb R^\Sigma$ with all coordinates
positive

$$S v(x) = -Z B \mathcal K(x^*) B^\top \mathrm{Exp}\bigl(Z^\top \mathrm{Ln}(x / x^*)\bigr).$$

They also state that, if the complex graph is connected, that is, there is at least one complex
and any two complexes are joined by a path in the undirected graph on the complexes in which two
distinct complexes are adjacent when some reaction goes from one to the other, then for every
thermodynamic equilibrium $x^{**}$ there is $d > 0$ with $\mathcal K(x^{**}) = d \mathcal K(x^*)$.

Source: [A. van der Schaft, S. Rao and B. Jayawardhana, *On the mathematical structure of balanced
chemical reaction networks governed by mass action kinetics* (§3.1 for the assumption on the rate
constants; §3.2.2, (19)–(21); Proposition 3.6)][vanderschaft2011balanced]
(not read; unverified). -/
theorem_wanted laplacianForm_of_isThermodynamicEquilibrium [DecidableEq ρ] (N : ReactionNetwork S ρ)
    [Fintype N.complexes] [DecidableEq N.complexes] (kf kr : ρ → ℝ)
    (hk : ∀ j, 0 ≤ kf j ∧ 0 ≤ kr j ∧ (kf j ≠ 0 ∨ kr j ≠ 0)) (xstar : S → ℝ)
    (hxstar : IsThermodynamicEquilibrium N kf kr xstar) :
    (∀ j, 0 < N.rate kf xstar j) ∧
      (∀ x : S → ℝ, (∀ s, 0 < x s) →
        Matrix.of (stoich N) *ᵥ netRate N kf kr x =
          -(complexMatrix N * incidenceMatrix N * diagonal (N.rate kf xstar) *
              (incidenceMatrix N)ᵀ) *ᵥ
            fun y => Real.exp (((complexMatrix N)ᵀ *ᵥ fun s => Real.log (x s / xstar s)) y)) ∧
      (N.linkageGraph.Connected → ∀ xstar₂ : S → ℝ, IsThermodynamicEquilibrium N kf kr xstar₂ →
        ∃ d : ℝ, 0 < d ∧ diagonal (N.rate kf xstar₂) = d • diagonal (N.rate kf xstar))

/-- **Equilibria of a detailed-balanced mass-action network.** Consider a reaction network on a
finite set $\Sigma$ of species with finitely many reactions $j \in R$, each read as the
reversible reaction $\mathrm{src}_j \rightleftharpoons \mathrm{prod}_j$ between complexes
$\mathrm{src}_j, \mathrm{prod}_j \in \mathbb N^\Sigma$, with forward and reverse rate constants
$k^{\mathrm{forw}}_j \ge 0$ and $k^{\mathrm{rev}}_j \ge 0$, not both zero for any $j$. Write
$x^y = \prod_{s \in \Sigma} x_s^{y_s}$, let $S$ be the stoichiometric matrix, whose column $j$ is
$\mathrm{prod}_j - \mathrm{src}_j$, and let
$v_j(x) = k^{\mathrm{forw}}_j x^{\mathrm{src}_j} - k^{\mathrm{rev}}_j x^{\mathrm{prod}_j}$, so that
the mass-action dynamics is $\dot x = S v(x)$. Let $x^*$ be a thermodynamic equilibrium: all
coordinates of $x^*$ are positive and $v(x^*) = 0$. Let $\mathrm{Ln}$ take the natural logarithm
of each coordinate, and let $\mathcal S$ be the image of $S$, the span of the reaction vectors.
Van der Schaft, Rao and Jayawardhana state that:

1. the positive equilibria, the $x \in \mathbb R^\Sigma$ with all coordinates positive and
   $S v(x) = 0$, are exactly the $x$ with all coordinates positive and
   $S^\top \mathrm{Ln}(x) = S^\top \mathrm{Ln}(x^*)$;
2. for every $x_0 \in \mathbb R^\Sigma$ with all coordinates positive, the positive stoichiometric
   compatibility class of $x_0$, the set of $x$ with all coordinates positive and
   $x - x_0 \in \mathcal S$, contains exactly one positive equilibrium.

Source: [A. van der Schaft, S. Rao and B. Jayawardhana, *On the mathematical structure of balanced
chemical reaction networks governed by mass action kinetics* (§3.1 for the assumption on the rate
constants; Theorem 4.1; §4.3, Proposition 4.4 and the proof of
Theorem 4.5)][vanderschaft2011balanced] (not read; unverified). -/
theorem_wanted positiveEquilibria_eq_and_existsUnique_of_isThermodynamicEquilibrium
    (N : ReactionNetwork S ρ) (kf kr : ρ → ℝ)
    (hk : ∀ j, 0 ≤ kf j ∧ 0 ≤ kr j ∧ (kf j ≠ 0 ∨ kr j ≠ 0)) (xstar : S → ℝ)
    (hxstar : IsThermodynamicEquilibrium N kf kr xstar) :
    {x | (∀ s, 0 < x s) ∧ Matrix.of (stoich N) *ᵥ netRate N kf kr x = 0} =
        {x | (∀ s, 0 < x s) ∧
          (Matrix.of (stoich N))ᵀ *ᵥ (fun s => Real.log (x s)) =
            (Matrix.of (stoich N))ᵀ *ᵥ (fun s => Real.log (xstar s))} ∧
      ∀ x₀ : S → ℝ, (∀ s, 0 < x₀ s) →
        ∃! x : S → ℝ, (∀ s, 0 < x s) ∧ x - x₀ ∈ N.stoichiometricSubspace ∧
          Matrix.of (stoich N) *ᵥ netRate N kf kr x = 0

/-- **Global forward solutions of a detailed-balanced mass-action network.** Consider a reaction
network on a finite set $\Sigma$ of species with finitely many reactions $j \in R$, each read as
the reversible reaction $\mathrm{src}_j \rightleftharpoons \mathrm{prod}_j$ between complexes
$\mathrm{src}_j, \mathrm{prod}_j \in \mathbb N^\Sigma$, with forward and reverse rate constants
$k^{\mathrm{forw}}_j \ge 0$ and $k^{\mathrm{rev}}_j \ge 0$, not both zero for any $j$. Write
$x^y = \prod_{s \in \Sigma} x_s^{y_s}$, let $S$ be the stoichiometric matrix, whose column $j$ is
$\mathrm{prod}_j - \mathrm{src}_j$, and let
$v_j(x) = k^{\mathrm{forw}}_j x^{\mathrm{src}_j} - k^{\mathrm{rev}}_j x^{\mathrm{prod}_j}$. Let
$x^*$ be a thermodynamic equilibrium (all coordinates positive and $v(x^*) = 0$). Van der Schaft,
Rao and Jayawardhana treat the solution of $\dot x = S v(x)$ from every positive initial state as
defined for all $t \ge 0$: for every $x_0 \in \mathbb R^\Sigma$ with all coordinates positive
there is a map $x : \mathbb R \to \mathbb R^\Sigma$ with $x(0) = x_0$ that has derivative
$S v(x(t))$ within $[0, \infty)$ at every $t \ge 0$ (a one-sided derivative at $t = 0$), so that it
solves $\dot x = S v(x)$ on $[0, \infty)$; only its values on $[0, \infty)$ matter.

Source: [A. van der Schaft, S. Rao and B. Jayawardhana, *On the mathematical structure of balanced
chemical reaction networks governed by mass action kinetics* (§3.1 for the assumption on the rate
constants; Theorems 4.2 and 4.5)][vanderschaft2011balanced] (not read; unverified). -/
theorem_wanted exists_forward_solution_of_isThermodynamicEquilibrium (N : ReactionNetwork S ρ)
    (kf kr : ρ → ℝ) (hk : ∀ j, 0 ≤ kf j ∧ 0 ≤ kr j ∧ (kf j ≠ 0 ∨ kr j ≠ 0)) (xstar : S → ℝ)
    (hxstar : IsThermodynamicEquilibrium N kf kr xstar) (x₀ : S → ℝ) (hx₀ : ∀ s, 0 < x₀ s) :
    ∃ x : ℝ → S → ℝ, x 0 = x₀ ∧
      ∀ t, 0 ≤ t →
        HasDerivWithinAt x (Matrix.of (stoich N) *ᵥ netRate N kf kr (x t)) (Set.Ici 0) t

/-- **Convergence of a detailed-balanced mass-action network.** Consider a reaction network on a
finite set $\Sigma$ of species with finitely many reactions $j \in R$, each read as the
reversible reaction $\mathrm{src}_j \rightleftharpoons \mathrm{prod}_j$ between complexes
$\mathrm{src}_j, \mathrm{prod}_j \in \mathbb N^\Sigma$, with forward and reverse rate constants
$k^{\mathrm{forw}}_j \ge 0$ and $k^{\mathrm{rev}}_j \ge 0$, not both zero for any $j$. Write
$x^y = \prod_{s \in \Sigma} x_s^{y_s}$, let $S$ be the stoichiometric matrix, whose column $j$ is
$\mathrm{prod}_j - \mathrm{src}_j$, and let
$v_j(x) = k^{\mathrm{forw}}_j x^{\mathrm{src}_j} - k^{\mathrm{rev}}_j x^{\mathrm{prod}_j}$. Let
$x^*$ be a thermodynamic equilibrium (all coordinates positive and $v(x^*) = 0$), let
$\mathrm{Ln}$ take the natural logarithm of each coordinate, and let $\mathcal E$ be the set of
$y \in \mathbb R^\Sigma$ with all coordinates positive and
$S^\top \mathrm{Ln}(y) = S^\top \mathrm{Ln}(x^*)$. Let $x : \mathbb R \to \mathbb R^\Sigma$ have
derivative $S v(x(t))$ within $[0, \infty)$ at every $t \ge 0$ (a one-sided derivative at
$t = 0$), so that it solves $\dot x = S v(x)$ on $[0, \infty)$, and let all coordinates of $x(0)$
be positive; only the values of $x$ on $[0, \infty)$ matter. Van der Schaft, Rao and Jayawardhana
state that $x(t)$ then converges to $\mathcal E$: the distance from $x(t)$ to $\mathcal E$, for
the maximum norm on $\mathbb R^\Sigma$, tends to $0$ as $t \to \infty$.

Source: [A. van der Schaft, S. Rao and B. Jayawardhana, *On the mathematical structure of balanced
chemical reaction networks governed by mass action kinetics* (§3.1 for the assumption on the rate
constants; Theorem 4.2)][vanderschaft2011balanced] (not read; unverified). -/
theorem_wanted tendsto_infDist_of_isThermodynamicEquilibrium (N : ReactionNetwork S ρ)
    (kf kr : ρ → ℝ) (hk : ∀ j, 0 ≤ kf j ∧ 0 ≤ kr j ∧ (kf j ≠ 0 ∨ kr j ≠ 0)) (xstar : S → ℝ)
    (hxstar : IsThermodynamicEquilibrium N kf kr xstar) (x : ℝ → S → ℝ)
    (hx : ∀ t, 0 ≤ t →
      HasDerivWithinAt x (Matrix.of (stoich N) *ᵥ netRate N kf kr (x t)) (Set.Ici 0) t)
    (hx₀ : ∀ s, 0 < x 0 s) :
    Tendsto (fun t => Metric.infDist (x t)
      {y | (∀ s, 0 < y s) ∧
        (Matrix.of (stoich N))ᵀ *ᵥ (fun s => Real.log (y s)) =
          (Matrix.of (stoich N))ᵀ *ᵥ (fun s => Real.log (xstar s))}) atTop (𝓝 0)

end WantedExt.Biology.DetailedBalancedLaplacianWanted
