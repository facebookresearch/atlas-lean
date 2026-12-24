/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.EmbeddedNetworks

/-!
# Lifting multistationarity from subnetworks and embedded networks: wanted statements

Joshi and Shiu lift multiple nondegenerate positive steady states, and multiple exponentially
stable ones, from a subnetwork with the same stoichiometric subspace, for every parametrized
family of kinetics, in particular from a network to the one obtained by making some of its
reactions reversible (Theorem 3.1, Corollary 3.5) (not read; unverified); and multiple
nondegenerate positive steady states from a sub-CFSTR to a fully open CFSTR (Corollary 3.6)
(not read; unverified), stated here for families whose inflow rates are positive for positive
parameters, the case its proof uses. For mass-action kinetics they lift multiple nondegenerate
positive steady states from a full-dimensional embedded network when every deleted species has a
flow-type subnetwork (Theorem 4.2, Corollary 4.6) (not read; unverified). The networks, kinetics,
steady states and flow-type subnetworks are those of `Domains.Biology.Dynamics.EmbeddedNetworks`.
The subnetwork and reversible-reaction statements are stated both for mass-action kinetics and
for a parametrized family of kinetics (`IsKineticsFamily`), the sub-CFSTR statement for a family
with positive inflow rates, and the embedded-network statements for mass-action kinetics.

## References

* B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
  arXiv:1108.5238v2, 2012, Sections 3 and 4 (not read; unverified).
-/

public section

namespace WantedExt.Biology.AtomsOfMultistationarityWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.FeinbergDecompositionWanted (subnetwork)
open Domains.Biology.Dynamics.EmbeddedNetworks

/-- **Lifting nondegenerate steady states from a subnetwork.** Let $N$ be the subnetwork of a
reaction network $G$ formed by the reactions of one block, keeping all species of $G$, with the
same stoichiometric subspace as $G$. If $N$ admits at least $m$ nondegenerate positive
mass-action steady states in one stoichiometric compatibility class, so does $G$. For $m = 2$:
multiple nondegenerate positive steady states lift from $N$ to $G$; when $N$ has finitely many,
$G$ has at least as many.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Theorem 3.1, first part (not read; unverified), stated there for every
parametrized family of kinetics, mass action among them. -/
theorem_wanted admitsNondegenerateSteadyStates_of_subnetwork {S ρ ι : Type*} [Fintype S]
    [Fintype ρ] [DecidableEq ι] (G : ReactionNetwork S ρ) (block : ρ → ι) (i : ι)
    (hS : (subnetwork G block i).stoichiometricSubspace = G.stoichiometricSubspace) {m : ℕ}
    (hN : AdmitsNondegenerateSteadyStates (subnetwork G block i) m) :
    AdmitsNondegenerateSteadyStates G m

/-- **Lifting exponentially stable steady states from a subnetwork.** Let $N$ be the subnetwork
of a reaction network $G$ formed by the reactions of one block, keeping all species of $G$, with
the same stoichiometric subspace as $G$. If $N$ admits at least $m$ exponentially stable
positive mass-action steady states in one stoichiometric compatibility class, so does $G$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Theorem 3.1, second part (not read; unverified), stated there for every
parametrized family of kinetics, mass action among them. -/
theorem_wanted admitsStableSteadyStates_of_subnetwork {S ρ ι : Type*} [Fintype S]
    [DecidableEq S] [Fintype ρ] [DecidableEq ι] (G : ReactionNetwork S ρ) (block : ρ → ι)
    (i : ι) (hS : (subnetwork G block i).stoichiometricSubspace = G.stoichiometricSubspace)
    {m : ℕ} (hN : AdmitsStableSteadyStates (subnetwork G block i) m) :
    AdmitsStableSteadyStates G m

/-- **Making reactions reversible lifts multistationarity.** Let $N$ be the subnetwork of a
reaction network $G$ formed by the reactions of one block, keeping all species of $G$, where
every other reaction of $G$ is the reverse of a reaction of $N$: $G$ is obtained from $N$ by
making some of its irreversible reactions reversible. If $N$ admits multiple nondegenerate
positive mass-action steady states, so does $G$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Corollary 3.5 (not read; unverified), stated there for every parametrized
family of kinetics, mass action among them. -/
theorem_wanted admitsNondegenerateSteadyStates_of_reverse {S ρ ι : Type*} [Fintype S]
    [Fintype ρ] [DecidableEq ι] (G : ReactionNetwork S ρ) (block : ρ → ι) (i : ι)
    (hrev : ∀ r, block r ≠ i → ∃ r', block r' = i ∧ G.src r = G.prod r' ∧ G.prod r = G.src r')
    (hN : AdmitsNondegenerateSteadyStates (subnetwork G block i) 2) :
    AdmitsNondegenerateSteadyStates G 2

/-- **Lifting nondegenerate steady states from a subnetwork, for a family of kinetics.** Let $K$
be a parametrized family of kinetics on the species of a reaction network $G$
(`IsKineticsFamily`), and let $N$ be the subnetwork of $G$ formed by the reactions of one block,
keeping all species of $G$, with the same stoichiometric subspace as $G$. If $N$ admits at least
$m$ nondegenerate positive steady states under $K$ in one stoichiometric compatibility class, so
does $G$. For $m = 2$: multiple nondegenerate positive $K$ steady states lift from $N$ to $G$;
when $N$ has finitely many, $G$ has at least as many.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Theorem 3.1, first part (not read; unverified). -/
theorem_wanted admitsNondegenerateKineticSteadyStates_of_subnetwork {S ρ ι : Type*} [Fintype S]
    [DecidableEq S] [Fintype ρ] [DecidableEq ι] {K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ}
    (hK : IsKineticsFamily K) (G : ReactionNetwork S ρ) (block : ρ → ι) (i : ι)
    (hS : (subnetwork G block i).stoichiometricSubspace = G.stoichiometricSubspace) {m : ℕ}
    (hN : AdmitsNondegenerateKineticSteadyStates K (subnetwork G block i) m) :
    AdmitsNondegenerateKineticSteadyStates K G m

/-- **Lifting exponentially stable steady states from a subnetwork, for a family of kinetics.**
Let $K$ be a parametrized family of kinetics on the species of a reaction network $G$
(`IsKineticsFamily`), and let $N$ be the subnetwork of $G$ formed by the reactions of one block,
keeping all species of $G$, with the same stoichiometric subspace as $G$. If $N$ admits at least
$m$ exponentially stable positive steady states under $K$ in one stoichiometric compatibility
class, so does $G$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Theorem 3.1, second part (not read; unverified). -/
theorem_wanted admitsStableKineticSteadyStates_of_subnetwork {S ρ ι : Type*} [Fintype S]
    [DecidableEq S] [Fintype ρ] [DecidableEq ι] {K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ}
    (hK : IsKineticsFamily K) (G : ReactionNetwork S ρ) (block : ρ → ι) (i : ι)
    (hS : (subnetwork G block i).stoichiometricSubspace = G.stoichiometricSubspace) {m : ℕ}
    (hN : AdmitsStableKineticSteadyStates K (subnetwork G block i) m) :
    AdmitsStableKineticSteadyStates K G m

/-- **Making reactions reversible lifts multistationarity, for a family of kinetics.** Let $K$ be
a parametrized family of kinetics on the species of a reaction network $G$ (`IsKineticsFamily`),
and let $N$ be the subnetwork of $G$ formed by the reactions of one block, keeping all species of
$G$, where every other reaction of $G$ is the reverse of a reaction of $N$: $G$ is obtained from
$N$ by making some of its irreversible reactions reversible. If $N$ admits multiple nondegenerate
positive steady states under $K$, so does $G$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Corollary 3.5 (not read; unverified). -/
theorem_wanted admitsNondegenerateKineticSteadyStates_of_reverse {S ρ ι : Type*} [Fintype S]
    [DecidableEq S] [Fintype ρ] [DecidableEq ι] {K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ}
    (hK : IsKineticsFamily K) (G : ReactionNetwork S ρ) (block : ρ → ι) (i : ι)
    (hrev : ∀ r, block r ≠ i → ∃ r', block r' = i ∧ G.src r = G.prod r' ∧ G.prod r = G.src r')
    (hN : AdmitsNondegenerateKineticSteadyStates K (subnetwork G block i) 2) :
    AdmitsNondegenerateKineticSteadyStates K G 2

-- With the species of `G` that do not occur in `N` kept as constant coordinates, the positive
-- steady states of `N` and their nondegeneracy are those of the sub-CFSTR on its own species.
/-- **Lifting multistationarity from a sub-CFSTR, for a family of kinetics.** Let $G$ be a fully
open CFSTR, let $K$ be a parametrized family of kinetics on its species (`IsKineticsFamily`) that
gives every inflow reaction $0 \to X_s$ a positive rate for every positive parameter, and let $N$
be the subnetwork of $G$ formed by the reactions of one block, keeping all species of $G$, that
contains the outflow reaction $X_s \to 0$ of every species $X_s$ occurring in its reactions: a
sub-CFSTR, with the species of $G$ that do not occur in it kept as constant coordinates. If $N$
admits multiple nondegenerate positive steady states under $K$, so does $G$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Corollary 3.6 (not read; unverified), where a sub-CFSTR is a network on its
own species. The source states the corollary for every parametrized family of kinetics; its proof
uses inflow rates that are positive for positive parameters (proof of Corollary 3.6, p. 12)
(not read; unverified). -/
theorem_wanted admitsNondegenerateKineticSteadyStates_of_subCFSTR {S ρ ι : Type*} [Fintype S]
    [DecidableEq S] [Fintype ρ] [DecidableEq ι] {K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ}
    (hK : IsKineticsFamily K)
    (hin : ∀ s (κ : ℝ), 0 < κ → ∀ x : S → ℝ, (∀ t, 0 ≤ x t) → 0 < K 0 (Pi.single s 1) κ x)
    (G : ReactionNetwork S ρ) (block : ρ → ι) (i : ι) (hG : IsFullyOpen G)
    (hN : ∀ s, (∃ r, block r = i ∧ (G.src r s ≠ 0 ∨ G.prod r s ≠ 0)) →
      ∃ r, block r = i ∧ G.src r = Pi.single s 1 ∧ G.prod r = 0)
    (hmulti : AdmitsNondegenerateKineticSteadyStates K (subnetwork G block i) 2) :
    AdmitsNondegenerateKineticSteadyStates K G 2

-- The source's condition that the reactions of `R` involve all species of `T` follows from
-- `hfull` (`involvesAll_of_stoichiometricSubspace_eq_top`), so it is not a hypothesis here.
/-- **Lifting nondegenerate steady states from an embedded network.** Let $N$ be the embedded
network of a reaction network $G$ defined by a set $T$ of species and a set $R$ of reactions.
Suppose that $N$ is full-dimensional (its stoichiometric subspace is all of $\mathbb{R}^T$) and
that every species of $G$ outside $T$ has a mass-action flow-type subnetwork in $G$. If $N$
admits at least $m$ nondegenerate positive mass-action steady states in one stoichiometric
compatibility class, so does $G$. For $m = 2$: multiple nondegenerate positive steady states lift
from $N$ to $G$; when $N$ has finitely many, $G$ has at least as many.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Theorem 4.2, first part (not read; unverified). -/
theorem_wanted admitsNondegenerateSteadyStates_of_embeddedNetwork {S ρ : Type*} [Fintype S]
    [Fintype ρ] (G : ReactionNetwork S ρ) (T : Finset S) (R : Finset ρ)
    (hfull : (embeddedNetwork G T R).stoichiometricSubspace = ⊤)
    (hflow : ∀ s ∉ T, ∃ R' : Finset ρ, IsFlowTypeSubnetwork G s R') {m : ℕ}
    (hN : AdmitsNondegenerateSteadyStates (embeddedNetwork G T R) m) :
    AdmitsNondegenerateSteadyStates G m

-- The source's condition that the reactions of `R` involve all species of `T` follows from
-- `hN` (`stoichiometricSubspace_eq_top_of_isCFSTR` and
-- `involvesAll_of_stoichiometricSubspace_eq_top`), so it is not a hypothesis here.
/-- **Lifting multistationarity from an embedded CFSTR.** Let $G$ be a fully open CFSTR and
$N$ an embedded network of $G$, defined by a set $T$ of species and a set $R$ of reactions, that
is itself a CFSTR. If $N$ admits multiple nondegenerate positive mass-action steady states, so
does $G$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Corollary 4.6 (not read; unverified). -/
theorem_wanted admitsNondegenerateSteadyStates_of_embeddedCFSTR {S ρ : Type*} [Fintype S]
    [DecidableEq S] [Fintype ρ] (G : ReactionNetwork S ρ) (T : Finset S) (R : Finset ρ)
    (hN : IsCFSTR (embeddedNetwork G T R)) (hG : IsFullyOpen G)
    (hmulti : AdmitsNondegenerateSteadyStates (embeddedNetwork G T R) 2) :
    AdmitsNondegenerateSteadyStates G 2

end WantedExt.Biology.AtomsOfMultistationarityWanted
