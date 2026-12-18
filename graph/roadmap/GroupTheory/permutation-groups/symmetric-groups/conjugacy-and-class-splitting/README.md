# Conjugacy and class splitting

Let $g$ permute a finite set $X$ with decidable equality. Let $m$ be the multiset of lengths of its nontrivial disjoint cycles, omitting fixed points. Every permutation of $X$ commuting with $g$ is even if and only if every entry of $m$ is odd, $|X|\le 1+\sum_{j\in m}j$, and no natural number occurs more than once in $m$.

## Idea

The inequality accounts for the missing cycles of length one. Along with the multiplicity condition, it allows at most one fixed point and at most one cycle of each larger length.

Source: Mathlib, [`Equiv.Perm.centralizer_le_alternating_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Alternating/Centralizer.lean#L217 "Equiv.Perm.centralizer_le_alternating_iff").

## Statements

- [When a permutation centralizer lies in the alternating group](when-the-centralizer-is-even.md)
- [Order of a permutation centralizer](order-of-a-permutation-centralizer.md)
- [Structure of a permutation centralizer by cycle length](centralizer-by-cycle-length.md)
- [Number of conjugacy classes inside a class contained in a normal subgroup](a-class-inside-a-normal-subgroup.md)
- [The centralizer of an even permutation inside the alternating group](centralizer-of-an-even-permutation.md)
- [When a symmetric-group class splits in the alternating group](when-a-symmetric-class-splits.md)
- [Conjugacy classes of the alternating group on four letters](classes-in-a-four.md)
- [Conjugacy classes of the alternating group on five letters](classes-in-a-five.md)
- [Conjugation transports the support](supports-under-conjugation.md)
