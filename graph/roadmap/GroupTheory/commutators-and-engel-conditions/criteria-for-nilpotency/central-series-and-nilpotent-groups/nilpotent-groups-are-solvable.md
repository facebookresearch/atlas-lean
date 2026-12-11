# Nilpotent groups are solvable

Every [nilpotent](../../nilpotent-group.md) group $G$ is [solvable](../../../soluble-finite-groups/solvable-group.md): its derived series $G^{(0)} = G$, $G^{(i+1)} = [G^{(i)}, G^{(i)}]$ reaches the trivial subgroup, $G^{(n)} = 1$ for some $n \ge 0$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Example 6.12(a), p. 93.
- Keith Conrad, *Subgroup series I*, expository notes, <https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf> (copy read on 10 December 2026), Theorem 5.3, p. 14.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Group.IsNilpotent.to_isSolvable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L963 "Group.IsNilpotent.to_isSolvable").
