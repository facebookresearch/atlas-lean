/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.SiphonPersistence
public import Domains.Biology.Dynamics.MassActionInjectivity
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Positive equilibria of mass-action networks: rank, sources and nondegeneracy

For a reaction network with $n$ species and $m$ reactions $a_j \to b_j$, with stoichiometric matrix
$\Gamma$ (columns $b_j - a_j$) of rank $r$, an $(n, m, r)$ network, and mass-action rate constants
$\kappa \in \mathbb R^m_{>0}$, the positive equilibria are the positive solutions of
$\Gamma(\kappa \circ x^A) = 0$, where $x^A$ is the vector of the monomials of the sources and
$\circ$ is the entrywise product. This module names the notions in which bounds on their number are
stated: the rank, the distinct sources and the set of positive equilibria, and proves the elementary
facts about them. An equilibrium is nondegenerate when it is not a degenerate steady state
(`MassActionInjectivity.IsDegenerateSteadyState`): the Jacobian of the mass-action field there
kills no nonzero vector of $\operatorname{im} \Gamma$. Dynamically nontrivial networks, whose
positive flux cone $\ker \Gamma \cap \mathbb R^m_{>0}$ is nonempty, are the consistent networks
(`SiphonPersistenceWanted.IsConsistent`).

## Main definitions

* `stoichiometricRank N`: the rank $r$ of the network, the dimension of the span of its reaction
  vectors.
* `sources N`: the finite set of its distinct sources (reactant complexes).
* `positiveEquilibria N κ`: the positive equilibria of the mass-action system with rate constants
  `κ`.

## Main results

* `stoichiometricRank_le`: $r \le n$ and $r \le m$.
* `positiveClass_eq_of_stoichiometricRank_eq`: for a network of full rank $r = n$, every positive
  stoichiometric class is the whole positive orthant.
* `not_isDegenerateSteadyState_iff_injective`: for a network of full rank, an equilibrium is not a
  degenerate steady state exactly when the Jacobian of the mass-action field there is injective.
* `isConsistent_of_mem_positiveEquilibria`: a network with a positive equilibrium for positive rate
  constants is dynamically nontrivial.

## References

* M. Banaji and E. Feliu, *Positive equilibria in mass action networks: geometry and bounds*,
  arXiv:2409.06877v5, Section 2.
-/

public section

namespace Domains.Biology.Dynamics.MassActionEquilibriumBounds

open MathlibExt.Biology.Dynamics.ComplexBalanced
open Domains.Biology.Dynamics.MassActionInjectivity (IsDegenerateSteadyState)
open WantedExt.Biology.Biophysics.SiphonPersistenceWanted (IsConsistent stoich)

variable {S ρ : Type*} (N : ReactionNetwork S ρ)

/-- **Rank of a reaction network.** For a reaction network with species $S$ and reaction vectors
$b_j - a_j$ (product minus source), the rank $r$ of its stoichiometric matrix $\Gamma$, whose
columns are the reaction vectors: the dimension of the stoichiometric subspace
$\operatorname{im} \Gamma$ they span in $\mathbb R^S$, taken to be $0$ when that span is
infinite-dimensional, which needs infinitely many species and reactions. A network with $n$
species, $m$ reactions and rank $r$ is an $(n, m, r)$ network, and it has full rank when
$r = n$.

Source: M. Banaji and E. Feliu, *Positive equilibria in mass action networks: geometry and bounds*,
arXiv:2409.06877v5, Section 2 (the rank $r := \operatorname{rank} \Gamma$ and $(n, m, r)$
networks). -/
noncomputable def stoichiometricRank : ℕ :=
  Module.finrank ℝ N.stoichiometricSubspace

-- Unfolds `stoichiometricRank`.
theorem stoichiometricRank_def :
    stoichiometricRank N = Module.finrank ℝ N.stoichiometricSubspace := by
  rw [stoichiometricRank]

/-- **Sources of a reaction network.** For a reaction network with finitely many species and
reactions, the finite set of its distinct sources: the reactant complexes $a_j$ of its reactions,
each counted once, as vectors of stoichiometric coefficients.

Source: M. Banaji and E. Feliu, *Positive equilibria in mass action networks: geometry and bounds*,
arXiv:2409.06877v5, Section 2 (the source of a reaction is its reactant complex) and Corollary 4.25
(distinct sources). -/
def sources [Fintype S] [Fintype ρ] : Finset (S → ℕ) :=
  Finset.univ.image N.src

-- Unfolds `sources`.
theorem sources_def [Fintype S] [Fintype ρ] : sources N = Finset.univ.image N.src := by
  rw [sources]

/-- **Positive equilibria of a mass-action system.** For a reaction network with finitely many
species $S$ and reactions $a_j \to b_j$, with source and product complexes $a_j, b_j$ as vectors of
stoichiometric coefficients, and real rate constants $\kappa$, the set $E_\kappa$ of the positive
equilibria of the mass-action system: the points $x \in \mathbb R^S$ with every coordinate positive
at which the mass-action field $\sum_j \kappa_j x^{a_j} (b_j - a_j)$ vanishes, where $x^{a_j}$ is
the monomial $\prod_s x_s^{a_{j s}}$ of the source $a_j$.

Source: M. Banaji and E. Feliu, *Positive equilibria in mass action networks: geometry and bounds*,
arXiv:2409.06877v5, Section 2 (the system (2.1) and the set $E_\kappa$, defined there for positive
rate constants). -/
def positiveEquilibria [Fintype S] [Fintype ρ] (κ : ρ → ℝ) : Set (S → ℝ) :=
  {x | (∀ s, 0 < x s) ∧ N.massActionField κ x = 0}

-- Unfolds membership in `positiveEquilibria`.
theorem mem_positiveEquilibria [Fintype S] [Fintype ρ] (κ : ρ → ℝ) (x : S → ℝ) :
    x ∈ positiveEquilibria N κ ↔ (∀ s, 0 < x s) ∧ N.massActionField κ x = 0 :=
  Iff.rfl

section Results

variable [Fintype S]

/-- **The rank is at most the numbers of species and of reactions.** For a reaction network with
$n$ species and $m$ reactions, its rank $r$ satisfies $r \le n$ and $r \le m$.

Source: M. Banaji and E. Feliu, *Positive equilibria in mass action networks: geometry and bounds*,
arXiv:2409.06877v5, Section 2 ($r \le \min\{n, m\}$). -/
theorem stoichiometricRank_le [Fintype ρ] :
    stoichiometricRank N ≤ Fintype.card S ∧ stoichiometricRank N ≤ Fintype.card ρ := by
  classical
  refine ⟨?_, ?_⟩
  · exact (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le
  · exact finrank_range_le_card (R := ℝ) fun r s => (N.prod r s : ℝ) - N.src r s

/-- **Full rank: one positive stoichiometric class.** For a reaction network with $n$ species and
full rank $r = n$, the stoichiometric subspace $\operatorname{im} \Gamma$, spanned by the columns
$b_j - a_j$ of the stoichiometric matrix $\Gamma$ (the reaction vectors, product minus source), is
all of $\mathbb R^n$, and every positive stoichiometric class
$(x_0 + \operatorname{im} \Gamma) \cap \mathbb R^n_{>0}$, for $x_0 \in \mathbb R^n$, is the whole
positive orthant $\mathbb R^n_{>0}$.

Source: derived here. -/
theorem positiveClass_eq_of_stoichiometricRank_eq (h : stoichiometricRank N = Fintype.card S) :
    N.stoichiometricSubspace = ⊤ ∧
      ∀ x₀ : S → ℝ, N.stoichiometricCompatibilityClass x₀ ∩ {x | ∀ s, 0 < x s} =
        {x | ∀ s, 0 < x s} := by
  have htop : N.stoichiometricSubspace = ⊤ :=
    Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fintype_fun_eq_card ℝ).symm)
  refine ⟨htop, fun x₀ => ?_⟩
  ext x
  simp only [Set.mem_inter_iff, ReactionNetwork.stoichiometricCompatibilityClass, htop,
    Submodule.mem_top, and_true]
  exact ⟨fun h => h.2, fun hx => ⟨fun s => (hx s).le, hx⟩⟩

/-- **Full rank: nondegeneracy is invertibility of the Jacobian.** For a reaction network with $n$
species, finitely many reactions and full rank $r = n$, real rate constants $\kappa$ and a point
$x \in \mathbb R^n$ at which the mass-action field vanishes, $x$ is not a degenerate steady state,
one at which the Jacobian of the mass-action field kills a nonzero vector of the stoichiometric
subspace, exactly when that Jacobian is injective on $\mathbb R^n$.

Source: derived here. -/
theorem not_isDegenerateSteadyState_iff_injective [Fintype ρ]
    (h : stoichiometricRank N = Fintype.card S) (κ : ρ → ℝ) {x : S → ℝ}
    (hx : N.massActionField κ x = 0) :
    ¬ IsDegenerateSteadyState N κ x ↔ Function.Injective (fderiv ℝ (N.massActionField κ) x) := by
  rw [IsDegenerateSteadyState, (positiveClass_eq_of_stoichiometricRank_eq N h).1, inf_top_eq,
    not_and, not_not, LinearMap.ker_eq_bot, ContinuousLinearMap.coe_coe]
  exact ⟨fun h' => h' hx, fun h' _ => h'⟩

/-- **Positive equilibria need a positive flux.** For a reaction network with finitely many
species and reactions $a_j \to b_j$ and positive rate constants $\kappa$, if the mass-action system
has a positive equilibrium, then the network is dynamically nontrivial: some vector with positive
entries lies in the kernel of its stoichiometric matrix $\Gamma$, whose columns are the reaction
vectors $b_j - a_j$.

Source: M. Banaji and E. Feliu, *Positive equilibria in mass action networks: geometry and bounds*,
arXiv:2409.06877v5, Section 2 (dynamically trivial networks admit no positive equilibria). -/
theorem isConsistent_of_mem_positiveEquilibria [Fintype ρ] {κ : ρ → ℝ} (hκ : ∀ r, 0 < κ r)
    {x : S → ℝ} (hx : x ∈ positiveEquilibria N κ) : IsConsistent N := by
  refine ⟨fun r => κ r * ∏ s, x s ^ N.src r s, fun r => ?_, fun j => ?_⟩
  · exact mul_pos (hκ r) (Finset.prod_pos fun s _ => pow_pos (hx.1 s) _)
  · have := congrFun hx.2 j
    simp only [ReactionNetwork.massActionField, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [stoich]
    ring

end Results

end Domains.Biology.Dynamics.MassActionEquilibriumBounds
