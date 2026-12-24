/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.GeneralizedMassAction

/-!
# Unique complex balancing equilibria of generalized mass action systems

Müller and Regensburger's main theorem on generalized mass action systems with finitely many
complexes and positive rate constants: suppose `S`, the stoichiometric subspace, and `S̃`, the
kinetic-order subspace, have the same sign vectors, and the orthogonal complement of `S` contains
a vector with positive coordinates. Then, once the system has a complex balancing equilibrium,
each stoichiometric compatibility class holds precisely one.

The uniqueness half is proved, for every class, in `Domains.Biology.Dynamics.GeneralizedMassAction`
(`subsingleton_complexBalancingEquilibria_of_signVectors_eq`). The source's proof of the existence
half uses its Theorem 3.8.

The statement keeps the standing assumptions of the source's networks that the structure
`GeneralizedReactionNetwork` leaves out: nonnegative complexes and kinetic-order complexes, and
every complex in some reaction. Like the structure and the source, it takes the kinetic-order
complexes pairwise distinct.

The second statement is the existence and uniqueness statement of the ATLAS page, for networks
whose kinetic-order complexes are arbitrary vectors of `ℝⁿ` that may repeat, with balance at every
complex (`KineticOrderNetwork`, `balancingEquilibria`).

## References

* [S. Müller and G. Regensburger, *Generalized mass action systems: Complex balancing equilibria
  and sign vectors of the stoichiometric and kinetic-order subspaces* (arXiv:1209.6488v1,
  Theorem 3.10)][mueller2012generalized]
* [G. Craciun, S. Müller, C. Pantea and P. Y. Yu, *A generalization of Birch's theorem and
  vertex-balanced steady states for generalized mass-action systems* (arXiv:1802.06919v3,
  Theorem 5.8)][craciun2019generalization]
* ATLAS roadmap page *Sign-vector criterion for unique complex balancing equilibria of generalized
  mass action systems*
-/

public section

namespace WantedExt.Biology.Dynamics.GeneralizedMassActionWanted

open Domains.Biology.Dynamics.GeneralizedMassAction

/-- **Exactly one complex balancing equilibrium per class under equal sign vectors.** Let a
generalized chemical reaction network on finitely many complexes $V$ have nonnegative complexes
$y_v \in \mathbb{R}^n$ and nonnegative kinetic-order complexes $\tilde y_v \in \mathbb{R}^n$ (the
complexes are pairwise distinct, as are the kinetic-order complexes), with every complex in some
reaction. Let $S$ be its stoichiometric subspace (the span of the reaction
vectors $y_w - y_v$) and $\tilde S$ its kinetic-order subspace (the span of the differences
$\tilde y_w - \tilde y_v$), both over the reactions $(v, w)$, and let $\kappa$ be positive rate
constants for which the set $\tilde Z$ of all complex balancing equilibria is nonempty: the
$c \in \mathbb{R}^n$ with positive coordinates such that at every complex $v$ the sum of
$\kappa_{(v, w)}\, c^{\tilde y_v}$ over the reactions $(v, w)$ leaving $v$ equals the sum of
$\kappa_{(u, v)}\, c^{\tilde y_u}$ over the reactions $(u, v)$ entering $v$, where
$c^{\tilde y} = \prod_i c_i^{\tilde y_i}$. If
$\sigma(S) = \sigma(\tilde S)$ and the sign vector $(+, \dots, +)$ lies in $\sigma(S^\perp)$, then
for every $c' \in \mathbb{R}^n$ with positive coordinates exactly one element of $\tilde Z$ lies in
the stoichiometric compatibility class
$(c' + S)_{\ge} = \{c \in c' + S : c_i \ge 0 \text{ for all } i\}$. Here $\sigma(U)$ is the set of
sign vectors (coordinatewise signs) of the vectors of a subspace $U$, and $S^\perp$ is the
orthogonal complement of $S$ for the dot product.

The source does not state the theorem for kinetic-order complexes with negative coordinates or
with repeated values.

Source: [S. Müller and G. Regensburger, *Generalized mass action systems: Complex balancing
equilibria and sign vectors of the stoichiometric and kinetic-order subspaces* (arXiv:1209.6488v1,
Theorem 3.10, p. 17)][mueller2012generalized]. -/
theorem_wanted existsUnique_complexBalancingEquilibrium_of_signVectors_eq
    {n : ℕ} {V : Type*} [Finite V] [DecidableEq V] (N : GeneralizedReactionNetwork n V)
    (hy : ∀ v i, 0 ≤ N.vertex v i) (hkin : ∀ v i, 0 ≤ N.kineticComplex v i)
    (hcover : ∀ v, ∃ e ∈ N.edges, e.1 = v ∨ e.2 = v)
    {κ : V × V → ℝ} (hκ : ∀ e ∈ N.edges, 0 < κ e)
    (hZ : (N.complexBalancingEquilibria κ).Nonempty)
    (hσ : N.network.stoichiometricSubspace.signVectors = N.kineticOrderSubspace.signVectors)
    (hpos : (fun _ => SignType.pos) ∈
      (N.network.stoichiometricSubspace.orthogonalBilin (dotProductBilin ℝ ℝ)).signVectors)
    {c' : Fin n → ℝ} (hc' : ∀ i, 0 < c' i) :
    ∃! c, c ∈ N.complexBalancingEquilibria κ ∧ (∀ i, 0 ≤ c i) ∧
      c - c' ∈ N.network.stoichiometricSubspace

/-- **Exactly one vertex-balancing equilibrium per class for arbitrary kinetic orders.** Let a
generalized chemical reaction network with arbitrary kinetic orders on finitely many complexes $V$
have pairwise distinct nonnegative complexes $y_v \in \mathbb{R}^n$ and kinetic-order complexes
$\tilde y_v \in \mathbb{R}^n$, which may have negative coordinates and need not be pairwise
distinct. Let $S$ be its stoichiometric subspace (the span of the reaction vectors $y_w - y_v$) and
$\tilde S$ its kinetic-order subspace (the span of the differences $\tilde y_w - \tilde y_v$), both
over the reactions $(v, w)$, and let $\kappa$ be positive rate constants for which the set
$\tilde Z$ of all vertex-balancing equilibria is nonempty: the $c \in \mathbb{R}^n$ with positive
coordinates such that at every complex $v$ the sum of $\kappa_{(v, w)}\, c^{\tilde y_v}$ over the
reactions $(v, w)$ leaving $v$ equals the sum of $\kappa_{(u, v)}\, c^{\tilde y_u}$ over the
reactions $(u, v)$ entering $v$, where $c^{\tilde y} = \prod_i c_i^{\tilde y_i}$. If
$\sigma(S) = \sigma(\tilde S)$ and the sign vector $(+, \dots, +)$ lies in $\sigma(S^\perp)$, then
for every $c' \in \mathbb{R}^n$ with positive coordinates exactly one element of $\tilde Z$ lies in
$c' + S$. Here $\sigma(U)$ is the set of sign vectors (coordinatewise signs) of the vectors of a
subspace $U$, and $S^\perp$ is the orthogonal complement of $S$ for the dot product.

Source: the ATLAS roadmap page *Sign-vector criterion for unique complex balancing equilibria of
generalized mass action systems*. Müller and Regensburger state it only for nonnegative, pairwise
distinct kinetic-order complexes [S. Müller and G. Regensburger, *Generalized mass action systems:
Complex balancing equilibria and sign vectors of the stoichiometric and kinetic-order subspaces*
(arXiv:1209.6488v1, Definition 2.12, p. 7, and Theorem 3.10, p. 17)][mueller2012generalized];
Craciun, Müller, Pantea and Yu state it, for networks in which every complex is the source of some
reaction, under hypotheses that the premises above imply [G. Craciun, S. Müller, C. Pantea and
P. Y. Yu, *A generalization of Birch's theorem and vertex-balanced steady states for generalized
mass-action systems* (arXiv:1802.06919v3, Theorem 5.8(i), p. 17)][craciun2019generalization]. -/
theorem_wanted existsUnique_balancingEquilibrium_of_signVectors_eq
    {n : ℕ} {V : Type*} [Finite V] [DecidableEq V] (N : KineticOrderNetwork n V)
    (hy : ∀ v i, 0 ≤ N.vertex v i) {κ : V × V → ℝ} (hκ : ∀ e ∈ N.edges, 0 < κ e)
    (hZ : (N.balancingEquilibria κ).Nonempty)
    (hσ : N.network.stoichiometricSubspace.signVectors = N.kineticOrderSubspace.signVectors)
    (hpos : (fun _ => SignType.pos) ∈
      (N.network.stoichiometricSubspace.orthogonalBilin (dotProductBilin ℝ ℝ)).signVectors)
    {c' : Fin n → ℝ} (hc' : ∀ i, 0 < c' i) :
    ∃! c, c ∈ N.balancingEquilibria κ ∧ c - c' ∈ N.network.stoichiometricSubspace

end WantedExt.Biology.Dynamics.GeneralizedMassActionWanted
