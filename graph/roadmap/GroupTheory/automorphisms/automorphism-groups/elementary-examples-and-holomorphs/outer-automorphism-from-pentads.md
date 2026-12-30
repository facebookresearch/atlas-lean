# The action on pentads gives an outer automorphism

Let $X=\{1,2,3,4,5,6\}$, let $S_6$ be its symmetric group and let $\mathcal P$ be the set of pentads on $X$. For $g\in S_6$, write $\rho(g)$ for the permutation of $\mathcal P$ that replaces each pair $\{i,j\}$ in each syntheme of a pentad by $\{g(i),g(j)\}$.

The map $\rho:S_6\to\operatorname{Sym}(\mathcal P)$ is an isomorphism. For every bijection $b:\mathcal P\to X$, the map $g\mapsto b\circ\rho(g)\circ b^{-1}$ is an outer automorphism of $S_6$.

## Depends on

- [Synthemes on six letters](synthemes-on-six-letters.md)
- [Pentads of synthemes](pentads-of-synthemes.md)
- [Symmetric group: the group of permutations of a set](../symmetric-group.md)
- [Action of a monoid or a group on a set](../../../permutation-groups/group-actions/group-action.md)
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Outer automorphism group](../../inner-automorphisms-and-characteristic-subgroups/outer-automorphism-group.md)

## Proof depends on

- [There are six pentads](six-pentads.md)
- [A group action is a homomorphism to the symmetric group](../../../permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md)
- [Normal subgroups of the symmetric group of degree at least five](../../../permutation-groups/symmetric-groups/normal-subgroups-of-symmetric-group.md)
- [First isomorphism theorem for groups](../../../group-basics/first-isomorphism-groups.md)
- [The alternating group has index two](../../../permutation-groups/symmetric-groups/order-of-alternating-group.md)
- [Stabilizer of a point under a group action](../../../permutation-groups/group-actions/stabilizer-group-action.md)
- [Conjugation homomorphism from a group to its automorphism group](../../inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md)

## Sources

- [B. Howard, J. Millson, A. Snowden and R. Vakil, *A description of the outer automorphism of S₆, and the invariants of six points in projective space*, arXiv:0710.5916v1 (2007), §1.4, p. 3][howard2007outer], for the action on pentads.
- [P. J. Cameron, *Notes on finite group theory* (October 2013), §2.2.6, pp. 54–55][cameron2013finite], for the construction with synthematic totals.

[howard2007outer]: https://arxiv.org/pdf/0710.5916v1
[cameron2013finite]: https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf
