/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Supersoluble maximal subgroups of full prime spectrum (Kourovka Notebook Problem 19.55)

Kourovka Notebook, Archive of Solved Problems, Problem 19.55 (V. S. Monakhov): suppose that in a
finite group `G` every maximal subgroup `M` with `π(M) = π(G)` is supersoluble. (a) What are the
non-abelian composition factors of `G`? (b) Determine the exact upper bounds for the nilpotency
length, the rank, and the `p`-length of `G` if `G` is soluble.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.KourovkaNotebookShared
public import MathlibExt.GroupTheory.RankUnbounded

@[expose] public section

namespace MathlibExt.GroupTheory.FullPrimeMaximalSupersolubleKourovka19Problem55Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 19.55 (V. S.
Monakhov). UnsolvedMath record UM-00701603 (`KOU-19.55`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`MathlibExt/GroupTheory/FullPrimeMaximalSupersolubleKourovka19Problem55.lean` defines
`IsSupersoluble` and `MaximalFullPrimeSupersoluble` and proves `fittingHeightUnbounded_holds`.
`MathlibExt/GroupTheory/FullPrimeMaximalSupersolubleKourovka19Problem55PLength.lean` proves
`pLengthAtMostOne_holds`, the `p`-length part of (b).
Supersolubility is expressed by generators `g₀, …, g_{n-1}` whose initial segments generate a
normal series with cyclic factors. A composition factor `S` of `G` is a simple group onto
which some subnormal subgroup of `G` maps (`IsCompositionFactor`). The nilpotency length is the
Fitting height (least length of a normal series with nilpotent factors). The rank of a soluble group
is read as the largest rank of its chief factors (Huppert's rank; a chief factor of a finite soluble
group is an elementary abelian `p`-group of order `p ^ k`, of rank `k`); in Moretó's groups `G_n =
V₁ ⋯ V_n` (proof of Theorem B) the minimal normal subgroup `V_n` is such a chief factor and its rank
tends to infinity. A chief factor of rank `k` is a section that needs `k` generators, so the target
also gives unbounded Prüfer rank (the largest number of generators a subgroup needs).

`MathlibExt.GroupTheory.RankUnbounded` proves the unboundedness of the rank in (b).
The remaining target asks whether every non-abelian simple group occurs in (a).
-/

open MathlibExt.GroupTheory.KourovkaNotebookShared

/-- **Kourovka 19.55(a) (Monakhov): every non-abelian simple group occurs.** The proposition that
for every finite non-abelian simple group $S$ there is a finite group $G$ such that $S$ is a
composition factor of $G$ and every maximal subgroup $M$ of $G$ with $\pi(M) = \pi(G)$ is
supersoluble, where $\pi(X)$ is the set of primes dividing the order of $X$. -/
def everyNonabelianSimpleGroupOccurs : Prop :=
  ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → (∃ a b : S, a * b ≠ b * a) →
    ∃ (G : Type) (_ : Group G) (_ : Finite G), MaximalFullPrimeSupersoluble G ∧
      IsCompositionFactor S G

/--
**Moretó: every non-abelian simple group occurs in Kourovka 19.55(a).** For every finite
non-abelian simple group $S$ there is a finite group $G$ such that $S$ is a composition factor of
$G$ and every maximal subgroup $M$ of $G$ with $\pi(M) = \pi(G)$ is supersoluble, where $\pi(X)$ is
the set of primes dividing the order of $X$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 19.55 (V. S.
Monakhov); resolution: A. Moretó, Finite groups whose maximal subgroups of order divisible by all
the primes are supersolvable, Monatsh. Math. 195 (2021), no. 3, 497-500 (arXiv:2010.04808),
Theorem A (every nonabelian simple group occurs as a composition factor), Theorem B (solvable
examples of arbitrarily large nilpotency length and rank) and Theorem C (the p-length is 1 for every
prime divisor p of |G|); Kourovka Archive, Problem 19.55, https://arxiv.org/abs/2010.04808.
-/
public theorem_wanted everyNonabelianSimpleGroupOccurs_holds : everyNonabelianSimpleGroupOccurs

end MathlibExt.GroupTheory.FullPrimeMaximalSupersolubleKourovka19Problem55Wanted
