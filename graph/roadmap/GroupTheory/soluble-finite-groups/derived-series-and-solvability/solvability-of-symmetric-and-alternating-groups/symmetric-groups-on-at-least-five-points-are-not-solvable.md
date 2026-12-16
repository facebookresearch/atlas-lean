# Symmetric groups on at least five points are not solvable

Let $X$ be a set, finite or infinite, with at least $5$ elements (its cardinality is at least $5$). Then the [symmetric group](../../../automorphisms/automorphism-groups/symmetric-group.md) $S_X$ of permutations of $X$ is not [solvable](../../solvable-group.md).

## Remarks

Milne, Chapter 6, p. 92, and Conrad I, Example 4.8, p. 8, and §5, p. 15, treat the finite symmetric groups $S_n$ for $n \ge 5$. The statement above includes infinite sets.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 6, p. 92 (for $n \ge 5$ the derived series of $S_n$ is $S_n \supset A_n \supset A_n \supset \cdots$).
- K. Conrad, *Subgroup series I*, author’s PDF generated 18 June 2025, <https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf>, Example 4.8, p. 8, and p. 15 ($S_n$ is not solvable for $n \ge 5$).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Equiv.Perm.not_isSolvable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Solvable.lean#L359 "Equiv.Perm.not_isSolvable").
