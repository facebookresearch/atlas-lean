# Symmetric groups on at most four points are solvable

Let $X$ be a finite set with at most $4$ elements. Then the [symmetric group](../../../automorphisms/automorphism-groups/symmetric-group.md) $S_X$ of permutations of $X$ is [solvable](../../solvable-group.md).

## Remarks

Conrad I, Example 4.8, p. 8, computes the terminating derived series of $S_3$ and $S_4$; Table 3, p. 14, lists both as solvable. The statement above also covers sets of sizes zero, one and two.

## Sources

- K. Conrad, *Subgroup series I*, author’s PDF generated 18 June 2025, <https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf>, Example 4.8, p. 8 (the derived series of $S_3$ and of $S_4$ reaches the trivial group), and Table 3, p. 14.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Equiv.Perm.isSolvable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Alternating/Simple.lean#L220 "Equiv.Perm.isSolvable").
