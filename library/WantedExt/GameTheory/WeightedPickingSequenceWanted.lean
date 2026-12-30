/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.FairDivision.WeightedNashWelfare
public import MathlibExt.GameTheory.FairDivision.WeightedPickingSequence
public import MathlibExt.GameTheory.WeightedEnvyFreeness

/-!
# A weighted picking sequence yields WEF1 allocations (wanted)

For agents with weights and nonnegative additive valuations of indivisible goods,
`weightedPickingSequence_isWEF1` states, as wanted, three results of Chakraborty, Igarashi,
Suksompong and Zick: every run of the weighted picking sequence protocol
(`IsWeightedPickingSequence`) produces an allocation that is weighted envy-free up to one good
(`IsWEF1`); every maximum weighted Nash welfare allocation (`IsMWNWAllocation`) is Pareto optimal;
and some maximum weighted Nash welfare allocation is not weighted envy-free up to one good.

## References

* [M. Chakraborty, A. Igarashi, W. Suksompong and Y. Zick, *Weighted Envy-Freeness in Indivisible
  Item Allocation* (§2; §3.2, Theorem 3.3; §4.1, Proposition 4.1; §5, Theorem
  5.1)][chakraborty2021weighted]
-/

public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

/-- **A weighted picking sequence yields WEF1 allocations.** Let $N$ be a finite set of agents and
$M$ a finite set of indivisible goods; agent $i$ has an additive valuation
$v_i(S) = \sum_{g \in S} v_i(g)$ with $v_i(g) \ge 0$ and a weight $w_i > 0$.

1. Consider the picking sequence in which, at each step, the agent $i$ minimizing $t_i / w_i$
   picks a good she values most among the remaining goods, where $t_i$ is the number of goods she
   has picked so far; ties between agents are broken by a fixed order of the agents, and ties
   between goods in any way (`IsWeightedPickingSequence`). The resulting complete allocation
   (`pickingAllocation`) is weighted envy-free up to one good (WEF1, `IsWEF1`).
2. Fix a largest set $N_{\max} \subseteq N$ of agents that can simultaneously receive bundles of
   positive value (`IsLargestPositiveSet`); several such sets may exist. An allocation that
   maximizes $\prod_{i \in N_{\max}} v_i(X_i)^{w_i}$ among the allocations giving every agent of
   $N_{\max}$ a bundle of positive value is a maximum weighted Nash welfare allocation
   (`IsMWNWAllocation`). Every such allocation, for every choice of $N_{\max}$, is Pareto optimal
   (`IsParetoOptimal`).
3. Maximum weighted Nash welfare allocations are not WEF1 in general: for some agents, goods,
   valuations and weights as above, some maximum weighted Nash welfare allocation is not WEF1.

Source: [M. Chakraborty, A. Igarashi, W. Suksompong and Y. Zick, *Weighted Envy-Freeness in
Indivisible Item Allocation* (§3.2, Algorithm 1 and Theorem 3.3, for item 1; §2, the definition
of MWNW allocations and footnote 3, and §5, Theorem 5.1, for item 2; §4.1, Proposition 4.1, for
item 3)][chakraborty2021weighted]. -/
theorem_wanted weightedPickingSequence_isWEF1 :
    (∀ (ι γ : Type) [Fintype ι] [LinearOrder ι] [Fintype γ] [DecidableEq γ] (v : ι → γ → ℝ)
      (w : ι → ℝ), (∀ i g, 0 ≤ v i g) → (∀ i, 0 < w i) →
      ∀ (m : ℕ) (pick : Fin m ≃ γ) (who : Fin m → ι), IsWeightedPickingSequence v w pick who →
        IsWEF1 v w (pickingAllocation pick who)) ∧
    (∀ (ι γ : Type) [Fintype ι] [DecidableEq ι] [Fintype γ] (v : ι → γ → ℝ) (w : ι → ℝ),
      (∀ i g, 0 ≤ v i g) → (∀ i, 0 < w i) →
      ∀ (S : Finset ι) (A : γ → ι), IsMWNWAllocation v w S A → IsParetoOptimal v A) ∧
    ∃ (n m : ℕ) (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ) (S : Finset (Fin n))
      (A : Fin m → Fin n), (∀ i g, 0 ≤ v i g) ∧ (∀ i, 0 < w i) ∧ IsMWNWAllocation v w S A ∧
        ¬ IsWEF1 v w A

end MathlibExt.GameTheory.FairDivision.Indivisible
