# An alternating group on a finite set of at least five points equals its commutator subgroup

Let $X$ be a finite set with at least $5$ elements, and let $A_X$ be the [alternating group](../../../permutation-groups/symmetric-groups/alternating-group.md) of $X$. Then the [commutator subgroup](../../../commutators-and-engel-conditions/commutator-subgroup.md) of $A_X$ is all of $A_X$: $[A_X, A_X] = A_X$.

## Sources

- K. Conrad, *Subgroup series I*, author’s PDF generated 18 June 2025, <https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf>, Example 4.7, p. 8 ($A_n' = A_n$ for $n \ge 5$).
- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 6, p. 92 (the derived series of $S_n$ for $n \ge 5$ is constant equal to $A_n$ after its first term).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`commutator_alternatingGroup_eq_top`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Alternating/Centralizer.lean#L279 "commutator_alternatingGroup_eq_top").
