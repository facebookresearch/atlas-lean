/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.PolynomialNetworks.MassActionTiers

/-!
# Bounded trajectories of weakly reversible networks with one linkage class

Let `N` be a reaction network with finitely many species and reactions that is a chemical reaction
network in the sense of the source's Definition 2.1 (not read; unverified), namely: every species
occurs in some complex, no reaction has equal source and product, and no two reactions have the same
source and product. Suppose also that `N` is weakly reversible
(`ReactionNetwork.IsWeaklyReversible`) and has exactly one linkage class
(`ReactionNetwork.numLinkageClasses N = 1`). Let the rate functions `κ` have bounded kinetics
(`HasBoundedKinetics`), and consider the trajectories `φ` of the non-autonomous mass-action system
`φ'(t) = ∑_r κ_r(t) φ(t)^{y_r} (y'_r - y_r)` (`ReactionNetwork.IsMassActionTrajectory`).

* `limsup_norm_lt_top`: every trajectory from a point with positive coordinates is bounded,
  `limsup_{t → ∞} |φ(t)| < ∞` (Theorem 3.12) (not read; unverified).
* `exists_lt_liminf_and_limsup_lt`: if one `δ > 0` has `liminf_{t → ∞} φ_s(t) > δ` for every species
  `s` and every trajectory from a positive stoichiometric compatibility class `P`, then one `ϱ > 0`
  has `ϱ < liminf_{t → ∞} φ_s(t) ≤ limsup_{t → ∞} φ_s(t) < 1/ϱ` for every species and every
  trajectory from `P` (Corollary 3.15) (not read; unverified).

Lower and upper limits are taken in `EReal`, and `|·|` is the maximum norm of `S → ℝ`. The positive
stoichiometric compatibility class of a point `c₀` with positive coordinates is the set of points of
`ReactionNetwork.stoichiometricCompatibilityClass N c₀` with positive coordinates. The source's tier
theorem, its Theorem 3.9 (not read; unverified), is proved for an arbitrary set of vectors as
`exists_isConservationRelationRespecting` in
`MathlibExt.Dynamics.PolynomialNetworks.MassActionTiers`. The statements without the three
conditions of the source's Definition 2.1 (not read; unverified), for every weakly reversible
network with one linkage class, are derived from these two in
`Domains.Biology.Dynamics.WeaklyReversibleBoundedness`.

## References

* [D. F. Anderson, *Boundedness of trajectories for weakly reversible, single linkage class reaction
  systems* (arXiv:1104.4992v2)][anderson2011boundedness] (not read; unverified)
-/

public section

namespace WantedExt.Biology.Dynamics.WeaklyReversibleBoundednessWanted

open Filter MathlibExt.Biology.Dynamics.ComplexBalanced

/-- **Weakly reversible networks with one linkage class have bounded trajectories** (Anderson's
boundedness theorem). Let $N$ be a reaction network with a finite set $S$ of species and finitely
many reactions, reaction $r$ turning the complex $y_r$ into the complex $y'_r$ (vectors of natural
numbers indexed by $S$). Suppose that every species has a positive coefficient in some complex, that
no reaction has $y_r = y'_r$, and that distinct reactions have distinct pairs $(y_r, y'_r)$, the
conditions under which the source defines a chemical reaction network (not read; unverified).
Suppose that $N$ is weakly reversible (for every reaction $y \to y'$ there is a directed path of
reactions from $y'$ back to $y$) and has exactly one linkage class (the graph on its complexes, the
sources and products of its reactions, in which two distinct complexes are adjacent when one reacts
to the other, has exactly one connected component). Let the rate functions $\kappa_r(t)$ be bounded:
some $\eta > 0$ has $\eta < \kappa_r(t) < 1/\eta$ for every reaction $r$ and every $t \ge 0$. Let
$\phi : \mathbb{R} \to \mathbb{R}^S$ satisfy $\phi(0) = x_0$ for a point $x_0$ with positive
coordinates and, at every $t \ge 0$, have derivative
$\sum_r \kappa_r(t)\, \phi(t)^{y_r}\, (y'_r - y_r)$ within $[0, \infty)$, where
$\phi(t)^{y_r} = \prod_{s \in S} \phi_s(t)^{y_{r,s}}$ with natural powers. Then
$\limsup_{t \to \infty} |\phi(t)| < \infty$, where $|x| = \max_{s \in S} |x_s|$ and the upper limit
is taken in the extended real line.

Source: [D. F. Anderson, *Boundedness of trajectories for weakly reversible, single linkage class
reaction systems* (arXiv:1104.4992v2, Theorem 3.12, with Definitions 2.1, 2.2, 2.4 and
2.7)][anderson2011boundedness] (not read; unverified). -/
theorem_wanted limsup_norm_lt_top {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (hS : ∀ s, ∃ r, N.src r s ≠ 0 ∨ N.prod r s ≠ 0)
    (hne : ∀ r, N.src r ≠ N.prod r) (hinj : Function.Injective fun r => (N.src r, N.prod r))
    (hwr : N.IsWeaklyReversible) (hone : N.numLinkageClasses = 1) {κ : ℝ → ρ → ℝ}
    (hκ : HasBoundedKinetics κ) {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) {φ : ℝ → S → ℝ}
    (hφ : N.IsMassActionTrajectory κ x₀ φ) :
    limsup (fun t => ((‖φ t‖ : ℝ) : EReal)) atTop < ⊤

/-- **Uniformly persistent weakly reversible networks with one linkage class are permanent**
(Anderson's permanence corollary). Let $N$ be a reaction network with a finite set $S$ of species
and finitely many reactions, reaction $r$ turning the complex $y_r$ into the complex $y'_r$ (vectors
of natural numbers indexed by $S$). Suppose that every species has a positive coefficient in some
complex, that no reaction has $y_r = y'_r$ and that distinct reactions have distinct pairs
$(y_r, y'_r)$, the conditions under which the source defines a chemical reaction network
(not read; unverified), that $N$ is weakly reversible (for every reaction $y \to y'$ there is a
directed path of reactions from $y'$ back to $y$), and that $N$ has exactly one linkage class (the
graph on its complexes, the sources and products of its reactions, in which two distinct complexes
are adjacent when one reacts to the other, has exactly one connected component). Let the rate
functions $\kappa_r(t)$ be bounded: some $\eta > 0$ has $\eta < \kappa_r(t) < 1/\eta$ for every
reaction $r$ and every $t \ge 0$. A trajectory from $x_0 \in \mathbb{R}^S$ is a map
$\phi : \mathbb{R} \to \mathbb{R}^S$ with $\phi(0) = x_0$ that, at every $t \ge 0$, has derivative
$\sum_r \kappa_r(t)\, \phi(t)^{y_r}\, (y'_r - y_r)$ within $[0, \infty)$, where
$\phi(t)^{y_r} = \prod_{s \in S} \phi_s(t)^{y_{r,s}}$ with natural powers. Let $c_0$ have positive
coordinates, and let $P$ be the set of points $x \in \mathbb{R}^S$ with positive coordinates such
that $x - c_0$ lies in the span of the reaction vectors $y'_r - y_r$. Suppose that there is
$\delta > 0$ such that every trajectory from a point of $P$ has
$\liminf_{t \to \infty} \phi_s(t) > \delta$ for every species $s$. Then there is $\varrho > 0$ such
that every trajectory from a point of $P$ has
$\varrho < \liminf_{t \to \infty} \phi_s(t) \le \limsup_{t \to \infty} \phi_s(t) < 1/\varrho$ for
every species $s$. Lower and upper limits are taken in the extended real line.

Source: [D. F. Anderson, *Boundedness of trajectories for weakly reversible, single linkage class
reaction systems* (arXiv:1104.4992v2, Corollary 3.15, with Definitions 2.1, 2.2, 2.4 and 2.7, and
with the positive stoichiometric compatibility classes defined after Definition 2.6,
p. 7)][anderson2011boundedness] (not read; unverified). -/
theorem_wanted exists_lt_liminf_and_limsup_lt {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (hS : ∀ s, ∃ r, N.src r s ≠ 0 ∨ N.prod r s ≠ 0)
    (hne : ∀ r, N.src r ≠ N.prod r) (hinj : Function.Injective fun r => (N.src r, N.prod r))
    (hwr : N.IsWeaklyReversible) (hone : N.numLinkageClasses = 1) {κ : ℝ → ρ → ℝ}
    (hκ : HasBoundedKinetics κ) {c₀ : S → ℝ} (hc₀ : ∀ s, 0 < c₀ s)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ ∈ N.stoichiometricCompatibilityClass c₀, (∀ s, 0 < x₀ s) →
      ∀ φ, N.IsMassActionTrajectory κ x₀ φ → ∀ s,
        (δ : EReal) < liminf (fun t => (φ t s : EReal)) atTop) :
    ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ x₀ ∈ N.stoichiometricCompatibilityClass c₀, (∀ s, 0 < x₀ s) →
      ∀ φ, N.IsMassActionTrajectory κ x₀ φ → ∀ s,
        (ϱ : EReal) < liminf (fun t => (φ t s : EReal)) atTop ∧
          liminf (fun t => (φ t s : EReal)) atTop ≤ limsup (fun t => (φ t s : EReal)) atTop ∧
          limsup (fun t => (φ t s : EReal)) atTop < ((1 / ϱ : ℝ) : EReal)

end WantedExt.Biology.Dynamics.WeaklyReversibleBoundednessWanted
