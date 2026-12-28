/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.MarkovChainChapmanKolmogorov

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainChapmanKolmogorov

namespace WantedExt.Probability.LatticeWalkForwardSiteProbabilityWanted

/-- **Forward site probability of a lattice walk with possible holding.** Consider the Markov walk
on the lattice $h\mathbb{Z}$ with spacing $h > 0$ and time step $\tau > 0$: from each site the
walk moves one step left with probability $q_L$, one step right with probability $q_R$, and
otherwise stays where it is, where $q_L, q_R \ge 0$ and $q_L + q_R \le 1$. Sites are indexed by
integers $n$, with site $n$ at position $nh$, and $p_n^m$ is the probability of being at site
$nh$ after $m$ steps. Then, for every $m$ and $n$,
$$p_n^{m+1} = q_R p_{n-1}^m + (1 - q_L - q_R) p_n^m + q_L p_{n+1}^m.$$ The conditions $h>0$,
$\tau>0$, $q_L,q_R\ge0$ and $q_L+q_R\le1$ are the source's setting; the specification does not use
them.

Source: V. Ivrii, *Partial Differential Equations*, University of Toronto APM346, Appendix 3.A,
forward update (3.A.1), p. 114,
https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=124. -/
theorem_wanted forward_site_probability
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℕ → Ω → ℤ) (ℱ : Filtration ℕ mΩ) (κ : Kernel ℤ ℤ) [IsMarkovKernel κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : ℝ) (_hh : 0 < h) (τ : ℝ) (_hτ : 0 < τ)
    (qL qR : ℝ) (_hqL : 0 ≤ qL) (_hqR : 0 ≤ qR) (_hqq : qL + qR ≤ 1)
    (hMC : IsMarkovChain X ℱ κ μ)
    (hkernel : ∀ i j : ℤ, (κ i {j}).toReal =
      if j = i - 1 then qL
      else if j = i then 1 - qL - qR
      else if j = i + 1 then qR else 0) :
    let p : ℕ → ℤ → ℝ := fun m n => ((μ.map (X m)) {n}).toReal
    ∀ (m : ℕ) (n : ℤ),
      p (m + 1) n = qR * p m (n - 1) + (1 - qL - qR) * p m n + qL * p m (n + 1)

end WantedExt.Probability.LatticeWalkForwardSiteProbabilityWanted
