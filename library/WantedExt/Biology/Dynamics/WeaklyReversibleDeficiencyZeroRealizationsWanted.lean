/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.WeaklyReversibleDeficiencyZeroRealizations

/-!
# Stability for networks with a weakly reversible deficiency-zero realization

A deferred result on mass-action systems with complexes in `ℝⁿ`, in the notation of
`Domains.Biology.Dynamics.WeaklyReversibleDeficiencyZeroRealizations`. A reaction network `N`
with complexes in `ℝⁿ` (`RealExponentNetwork (Fin n) ρ`) is realizable by a weakly reversible
deficiency-zero E-graph `G` (`IsWR0 G`, `IsRealizableBy N G.network`), and `N` has positive rate
constants `k`. The mass-action field of `(N, k)` uses real exponents, so solutions are taken in
the positive orthant. Distances are in the sup norm, and the class of a positive state `x⋆` is
`x⋆ + 𝒮_G`, where `𝒮_G` is the stoichiometric subspace of `G`.

## Main statements

* `localAsymptoticStability_of_isRealizableBy`: every positive zero `x⋆` of the field of `(N, k)`
  is locally asymptotically stable relative to its class: positive forward solutions exist from
  every state of the class near `x⋆`, stay near `x⋆` when they start near it, and converge to
  `x⋆` when they start close enough.

The existence and uniqueness of the positive zero in each class is proved as
`existsUnique_equilibrium_of_isRealizableBy` in the module above, and the case of natural-number
complexes as `NatComplexes.localAsymptoticStability_of_isRealizableBy` there.

## References

* [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
  realizations of reaction networks*][buxton2025realizations] (not read; unverified)
-/

public section

open Domains.Biology.Dynamics.WeaklyReversibleDeficiencyZeroRealizations
open MathlibExt.Biology.Dynamics (RealExponentNetwork)
open Domains.Biology.Dynamics.ComplexBalancedGLV (EGraph)

namespace WantedExt.Biology.Dynamics.WeaklyReversibleDeficiencyZeroRealizationsWanted

/-- **Local asymptotic stability for a network with a weakly reversible deficiency-zero
realization.** Let $N$ be a network of finitely many reactions between complexes in $\mathbb{R}^n$,
for $n$ species, and let $G$ be an E-graph with finitely many vertices that is weakly reversible and
of deficiency zero, with stoichiometric subspace $S_G$, by which $N$ is realizable: for every
positive rate vector $\kappa$ on $N$ there are positive rate constants on the edges of $G$ whose
mass-action field equals that of $(N, \kappa)$ at every $x$ with all coordinates positive. Here an
E-graph is a finite directed graph without self-loops whose vertices are distinct points of
$\mathbb{R}^n$, read as a reaction network with one reaction per edge; it is weakly reversible when
every edge $y \to y'$ has a directed path of edges back from $y'$ to $y$, and of deficiency zero
when $|V| - \ell - \dim S_G = 0$ for its vertex set $V$, the number $\ell$ of connected components
of its underlying undirected graph and its stoichiometric subspace $S_G$ (the span of its edge
vectors $y' - y$). Let $\kappa$ be positive rate constants on $N$, let
$f(x) = \sum_r \kappa_r x^{y_r} (y'_r - y_r)$ be the mass-action field of $(N, \kappa)$, summed over
the reactions $y_r \to y'_r$ of $N$ with $x^y = \prod_s x_s^{y_s}$ (real exponents), and let
$x^\star \in \mathbb{R}^n$ have positive coordinates with $f(x^\star) = 0$. Solutions are taken in
the positive orthant, where $f$ with real exponents is defined. Then, with the sup norm and with
solutions $x$ of $\dot x = f(x)$ on $[0, \infty)$ whose coordinates stay positive: there is
$\eta > 0$ such that from every $z$ with $z - x^\star \in S_G$ and
$\lVert z - x^\star \rVert < \eta$ such a solution starts; for every $\varepsilon > 0$ there is
$\eta > 0$ such that every such solution with $x(0) - x^\star \in S_G$ and
$\lVert x(0) - x^\star \rVert < \eta$ satisfies $\lVert x(t) - x^\star \rVert < \varepsilon$ for all
$t \ge 0$; and there is $\eta > 0$ such that every such solution with $x(0) - x^\star \in S_G$ and
$\lVert x(0) - x^\star \rVert < \eta$ converges to $x^\star$.

Source: [N. Buxton, G. Craciun, A. Deshpande and C. Pantea, *Weakly reversible deficiency zero
realizations of reaction networks* (Theorem 2.4, p. 6; Section 1, p. 2; Section 6, p.
16)][buxton2025realizations] (not read; unverified). The source does not prove Theorem 2.4 (p. 6)
(not read; unverified); it cites earlier work for it. -/
theorem_wanted localAsymptoticStability_of_isRealizableBy {n : ℕ} {ρ V : Type*} [Fintype ρ]
    [Fintype V] {N : RealExponentNetwork (Fin n) ρ} {G : EGraph n V} (hG : IsWR0 G)
    (h : IsRealizableBy N G.network) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {xstar : Fin n → ℝ}
    (hxstar : ∀ s, 0 < xstar s) (heq : N.massActionField k xstar = 0) :
    (∃ η > 0, ∀ z : Fin n → ℝ, z - xstar ∈ G.network.stoichiometricSubspace →
      ‖z - xstar‖ < η → ∃ x : ℝ → Fin n → ℝ, x 0 = z ∧
        ∀ t, 0 ≤ t → (∀ s, 0 < x t s) ∧ HasDerivAt x (N.massActionField k (x t)) t) ∧
    (∀ ε > 0, ∃ η > 0, ∀ x : ℝ → Fin n → ℝ,
      (∀ t, 0 ≤ t → (∀ s, 0 < x t s) ∧ HasDerivAt x (N.massActionField k (x t)) t) →
        x 0 - xstar ∈ G.network.stoichiometricSubspace → ‖x 0 - xstar‖ < η →
          ∀ t, 0 ≤ t → ‖x t - xstar‖ < ε) ∧
    (∃ η > 0, ∀ x : ℝ → Fin n → ℝ,
      (∀ t, 0 ≤ t → (∀ s, 0 < x t s) ∧ HasDerivAt x (N.massActionField k (x t)) t) →
        x 0 - xstar ∈ G.network.stoichiometricSubspace → ‖x 0 - xstar‖ < η →
          Filter.Tendsto x Filter.atTop (nhds xstar))

end WantedExt.Biology.Dynamics.WeaklyReversibleDeficiencyZeroRealizationsWanted
