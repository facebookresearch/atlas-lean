# The 3-cycle $(123)$ moves an admissible triangle division

Let $X=\{1,\ldots,6\}$, and let $\sigma=(123)$ be the permutation of $X$ sending $1$ to $2$, $2$ to $3$, and $3$ to $1$, and fixing $4,5,6$. Relabeling applies $\sigma$ to the vertices of every triangle in both parts. At least one [admissible triangle division](admissible-triangle-divisions.md) on $X$ is changed by this relabeling, even when the parts are unordered.

## Proof

If $\sigma$ fixed a division, its induced permutation of the two parts would have order dividing three, so it would preserve each part separately. In the tetrahedron on $\{1,2,3,4\}$, the three faces containing $4$ are cycled by $\sigma$. They would therefore all lie in the same part, contradicting tetrahedron balance. Thus no admissible division is fixed, and there are six admissible divisions, so in particular one is moved.

## Depends on

- [Admissible triangle divisions](admissible-triangle-divisions.md)
- [Symmetric group: the group of permutations of a set](../symmetric-group.md)

## Proof depends on

- [There are six admissible triangle divisions](six-admissible-triangle-divisions.md)

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of S₆, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303. In arXiv:0710.5916v1 (2007), §1.1, p. 1, records nontriviality of $(123)$ on the pentagons; §1.2, p. 2, identifies the corresponding triangle divisions and gives their tetrahedron condition.
