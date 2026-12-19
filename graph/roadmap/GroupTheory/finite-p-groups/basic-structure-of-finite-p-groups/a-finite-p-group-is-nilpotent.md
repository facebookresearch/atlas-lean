# A finite p-group is nilpotent

Let $p$ be a prime and let $G$ be a finite $p$-group, in the sense that for every $g \in G$ there is a natural number $k$ with $g^{p^k} = 1$. Then $G$ is [nilpotent](../../commutators-and-engel-conditions/nilpotent-group.md).

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Corollary 6.17, p. 95, where a finite $p$-group is a group whose order is a power of $p$; for finite groups the two notions agree (Corollary 4.14, p. 62).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`IsPGroup.isNilpotent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L1077 "IsPGroup.isNilpotent").
