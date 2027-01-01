/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.IrreducibilityPetiteSetsAperiodicity

/-!
# Maximal irreducibility measures exist

The repository page states that a Markov chain which is $\varphi$-irreducible for some nonzero
measure $\varphi$ has a maximal irreducibility measure: a probability measure $\psi$ that is an
irreducibility measure, that, among nonzero measures, dominates precisely the irreducibility
measures, and whose null sets are reached from a $\psi$-null set of starting points only. This
module states the result with the bundled definitions of
`MarkovChain.irreducibilityPetiteSetsAperiodicity`; its proof is wanted.

## Main statement

* `MathlibExt.Probability.MaximalIrreducibilityMeasure.exists_maximal_irreducibility_measure`:
  existence of a maximal irreducibility measure.

## References

* [S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability* (Section 4.2,
  Proposition 4.2.2, items (i)–(iii))][meyn2005markov] (not read; unverified)
-/

public section

open MeasureTheory ProbabilityTheory MarkovChain

namespace MathlibExt.Probability.MaximalIrreducibilityMeasure

/-- **Maximal irreducibility measures exist.** Let $\Phi$ be a Markov chain on
$(\mathsf X, \mathcal B(\mathsf X))$, with the notation of the definitions of irreducibility,
petite sets and aperiodicity. The repository page states that if $\Phi$ is $\varphi$-irreducible
for some nonzero measure $\varphi$, then there is a probability measure $\psi$ on
$\mathcal B(\mathsf X)$ such that:

1. $\Phi$ is $\psi$-irreducible;
2. for every nonzero measure $\varphi'$, the chain $\Phi$ is $\varphi'$-irreducible if and only
   if $\varphi'$ is absolutely continuous with respect to $\psi$;
3. if $\psi(A) = 0$, then $\psi\{y : L(y, A) > 0\} = 0$.

In the statement below, the chain is given by its Markov kernel $P$, the notions are the bundled
ones of `MarkovChain.irreducibilityPetiteSetsAperiodicity X P`, item 1 reads "$\psi$-irreducible"
with $\psi$ in the role of $\varphi$, as item 2 does for $\varphi'$, and the sets $A$ of item 3
range over $\mathcal B(\mathsf X)$.

Source: as stated on the repository page
`graph/roadmap/Probability/markov-chains/foster-lyapunov-criteria/`
`geometric-ergodicity-of-irreducible-chains/maximal-irreducibility-measures-exist.md`, which
credits [S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability* (Section 4.2,
Proposition 4.2.2, items (i)–(iii))][meyn2005markov] (not read; unverified). -/
theorem_wanted exists_maximal_irreducibility_measure {X : Type*} [MeasurableSpace X]
    (P : Kernel X X) [IsMarkovKernel P]
    (h : ∃ φ : Measure X, φ ≠ 0 ∧ (irreducibilityPetiteSetsAperiodicity X P).1.phiIrreducible φ) :
    ∃ ψ : Measure X, IsProbabilityMeasure ψ ∧
      (irreducibilityPetiteSetsAperiodicity X P).1.phiIrreducible ψ ∧
      (∀ φ' : Measure X, φ' ≠ 0 →
        ((irreducibilityPetiteSetsAperiodicity X P).1.phiIrreducible φ' ↔ φ' ≪ ψ)) ∧
      ∀ A : Set X, MeasurableSet A → ψ A = 0 →
        ψ {y | 0 < (irreducibilityPetiteSetsAperiodicity X P).1.hittingProbability y A} = 0

end MathlibExt.Probability.MaximalIrreducibilityMeasure
