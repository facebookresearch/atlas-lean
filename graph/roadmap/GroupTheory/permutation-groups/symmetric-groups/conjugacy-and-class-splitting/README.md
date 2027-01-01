# Conjugacy and class splitting

Let $g$ permute a finite set $X$ with decidable equality. Let $m$ be the multiset of lengths of its nontrivial disjoint cycles, omitting fixed points. Every permutation of $X$ commuting with $g$ is even if and only if every entry of $m$ is odd, $|X|\le 1+\sum_{j\in m}j$, and no natural number occurs more than once in $m$.

## Idea

For an even permutation on at least two letters, passing from the symmetric group to the alternating group can divide its conjugacy class into two equally large classes. [This happens precisely when no odd permutation commutes with it](when-a-symmetric-class-splits.md). The cycle lengths let us test this without searching the centralizer. On five letters a 5-cycle passes the test; a 3-cycle has two fixed letters, and a double transposition has even cycle lengths, so neither of those classes splits.

Source: Mathlib, [`Equiv.Perm.centralizer_le_alternating_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Alternating/Centralizer.lean#L217 "Equiv.Perm.centralizer_le_alternating_iff").

## Statements

- [When a permutation centralizer lies in the alternating group](when-the-centralizer-is-even.md)
- [Order of a permutation centralizer](order-of-a-permutation-centralizer.md) — counts the commuting permutations before imposing the parity condition.
- [Structure of a permutation centralizer by cycle length](centralizer-by-cycle-length.md) — describes the structure behind that count, one cycle length at a time.
- [Number of conjugacy classes inside a class contained in a normal subgroup](a-class-inside-a-normal-subgroup.md) — gives the general class-count formula for passage to a normal subgroup.
- [The centralizer of an even permutation inside the alternating group](centralizer-of-an-even-permutation.md) — identifies the part of the symmetric-group centralizer that survives in the alternating group.
- [When a symmetric-group class splits in the alternating group](when-a-symmetric-class-splits.md) — applies the parity test to decide whether an even permutation has one class or two after restriction.
- [Number of even permutations of a given cycle type](even-permutations-of-a-given-cycle-type.md)
- [Conjugacy classes of the alternating group on four letters](classes-in-a-four.md) — shows splitting for the 3-cycles on four letters.
- [Conjugacy classes of the alternating group on five letters](classes-in-a-five.md) — illustrates the distinction between 3-cycles and 5-cycles on five letters.
- [Conjugation transports the support](supports-under-conjugation.md) — tracks the moved points when the letters of a permutation are relabelled.
