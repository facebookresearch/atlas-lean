/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.MultistationarityPositiveParameterization

/-!
# The sign of the parameterized determinant and the number of positive equilibria

`multistationarity_of_parameterizedDeterminant` states that, for a dissipative reaction system
without boundary equilibria in the classes with positive points and with a positive
parameterization $\Phi$ of its positive equilibria, the sign of $a(\hat x) = \det M(\Phi(\hat x))$
on $\mathbb{R}^m_{>0}$ decides between a unique positive equilibrium in every class and several
positive equilibria in the class with $c = W \Phi(\hat x)$.
-/

public section

namespace WantedExt.Biology.Biophysics.MultistationarityPositiveParameterizationWanted

open WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted
open Domains.Biology.Biophysics.MultistationarityPositiveParameterization

variable {n ℓ d : ℕ}

/-- **Sign of the parameterized determinant and the number of positive equilibria.** For a
reaction system with $\mathcal C^1$ rates, nonnegative on the nonnegative orthant, with
$v_j(x) = 0$ whenever a reactant species of reaction $j$ is absent, stoichiometric matrix $N$ of
rank $s$ and a row-reduced conservation matrix $W$ with pivots, the repository page states that,
under (i) the semiflow is dissipative, (ii) no class $P_c$ with $P_c^+ \neq \emptyset$ contains
boundary equilibria and (iii) $\Phi$ is a positive parameterization of the positive equilibria,
with $a(\hat x) = \det M(\Phi(\hat x))$:

1. if $\operatorname{sign} a(\hat x) = (-1)^s$ for all $\hat x \in \mathbb{R}^m_{>0}$, every class
   with $P_c^+ \neq \emptyset$ contains exactly one positive equilibrium, and it is nondegenerate;
2. if $\operatorname{sign} a(\hat x) = (-1)^{s+1}$ for some $\hat x \in \mathbb{R}^m_{>0}$, the
   class with $c = W \Phi(\hat x)$ contains at least two positive equilibria, at least one of them
   nondegenerate, and if all its positive equilibria are nondegenerate, it contains finitely many,
   an odd number and at least three.

Reading the classes with nonempty interior as those with $P_c^+ \neq \emptyset$ is the reading
introduced here.

Source: as stated on the repository page
[Parameter regions for multistationarity via positive parameterizations](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/reaction-network-structure/semidefinite-classification-of-parameter-regions/parameter-regions-for-multistationarity-via-positive-parameterizations.md),
which credits [C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, *Identifying parameter regions for
multistationarity* (Corollary 2)][conradi2017identifying] (not read; unverified). -/
public theorem_wanted multistationarity_of_parameterizedDeterminant (G : ReactionSystem n ℓ)
    (hG : G.Admissible) (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation G.N W piv) (hdiss : G.Dissipative W)
    (hbd : ∀ c, (posClassSet W c).Nonempty → ∀ x ∈ classSet W c, (∃ i, x i = 0) → G.f x ≠ 0)
    {m : ℕ} (Φ : (Fin m → ℝ) → Fin n → ℝ) (hΦ : IsPositiveParameterization G m Φ) :
    ((∀ ξ : Fin m → ℝ, (∀ i, 0 < ξ i) →
        SignType.sign (parameterizedDeterminant G W piv Φ ξ) = (-1) ^ G.N.rank) →
      ∀ c, (posClassSet W c).Nonempty →
        (∃! x, x ∈ posClassSet W c ∧ G.f x = 0) ∧
          ∀ x ∈ posClassSet W c, G.f x = 0 → G.Nondegenerate x) ∧
    ∀ ξ : Fin m → ℝ, (∀ i, 0 < ξ i) →
      SignType.sign (parameterizedDeterminant G W piv Φ ξ) = (-1) ^ (G.N.rank + 1) →
        (∃ x ∈ posClassSet W (W.mulVec (Φ ξ)), ∃ y ∈ posClassSet W (W.mulVec (Φ ξ)),
            x ≠ y ∧ G.f x = 0 ∧ G.f y = 0) ∧
          (∃ x ∈ posClassSet W (W.mulVec (Φ ξ)), G.f x = 0 ∧ G.Nondegenerate x) ∧
          ((∀ x ∈ posClassSet W (W.mulVec (Φ ξ)), G.f x = 0 → G.Nondegenerate x) →
            ∃ E : Finset (Fin n → ℝ),
              (∀ x, x ∈ E ↔ x ∈ posClassSet W (W.mulVec (Φ ξ)) ∧ G.f x = 0) ∧
                3 ≤ E.card ∧ Odd E.card)

end WantedExt.Biology.Biophysics.MultistationarityPositiveParameterizationWanted
