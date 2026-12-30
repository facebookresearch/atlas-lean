/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import MathlibExt.Topology.AutFnFiniteIndexPositiveBetti

/-!
# Infinite cyclic quotients and the first Betti number

The first Betti number is `firstBettiRank`, the rank of the abelianization as a `ℤ`-module, and
the infinite cyclic group is the multiplicative group `Multiplicative ℤ`.
-/

public section

namespace WantedExt.GroupTheory.InfiniteCyclicQuotientsWanted

open MathlibExt.Topology.AutFnFiniteIndexPositiveBettiWanted

/--
**The first Betti number detects infinite cyclic quotients and their uniqueness.** Let $G$ be a
group with a finite generating set, and write $b(G)$ for its first Betti number
`firstBettiRank G`, the rank, as a cardinal, of the abelianization of $G$ viewed as a
$\mathbb Z$-module. Then:

1. $G$ has a normal subgroup $H$ with $G/H$ isomorphic to the infinite cyclic group $\mathbb Z$,
   taken as the multiplicative group `Multiplicative ℤ`, exactly when $b(G) \ge 1$;
2. $G$ has exactly one normal subgroup $H$ with $G/H$ isomorphic to $\mathbb Z$ exactly when
   $b(G) = 1$.

Source: [B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, *Algorithmic recognition of
infinite cyclic extensions*, arXiv:1509.05879v2 (Lemma 2.1, the case $k = 1$, Section 2,
pp. 3–4)][cavallo2016algorithmicArxivV2]; the article appeared in Journal of Pure and Applied
Algebra 221 (2017), no. 9, 2157–2179 (not read; unverified).
-/
public theorem_wanted firstBettiRank_detects_infinite_cyclic_quotients (G : Type*) [Group G]
    [_fg : Group.FG G] :
    ((∃ (H : Subgroup G) (_ : H.Normal), Nonempty (G ⧸ H ≃* Multiplicative ℤ)) ↔
        1 ≤ firstBettiRank G) ∧
      ((∃! H : Subgroup G, ∃ (_ : H.Normal), Nonempty (G ⧸ H ≃* Multiplicative ℤ)) ↔
        firstBettiRank G = 1)

end WantedExt.GroupTheory.InfiniteCyclicQuotientsWanted
