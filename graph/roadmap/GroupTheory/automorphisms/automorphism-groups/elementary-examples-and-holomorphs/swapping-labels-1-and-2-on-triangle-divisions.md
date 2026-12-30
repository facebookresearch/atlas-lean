# Swapping labels 1 and 2 on triangle divisions

Let $X=\{1,2,3,4,5,6\}$ and let $\mathcal C$ be the set of admissible triangle divisions on $X$. The permutation of $\mathcal C$ obtained by relabeling with $(12)$ is a product of three disjoint transpositions.

## Depends on

- [Admissible triangle divisions](admissible-triangle-divisions.md)
- [Transposition](../../../permutation-groups/symmetric-groups/cycles-and-transpositions/transposition.md)

## Proof depends on

- [There are six admissible triangle divisions](six-admissible-triangle-divisions.md)

## Proof

Write the two blocks of a division as two colors. Suppose $(12)$ fixes the division as an unordered pair of blocks. It cannot exchange the blocks, since the triangle $\{1,2,3\}$ is fixed. Thus it preserves each color.

Let $R=\{3,4,5,6\}$ and take distinct $a,b\in R$. The tetrahedron on $\{1,2,a,b\}$ has faces $\{1,a,b\}$ and $\{2,a,b\}$ exchanged by $(12)$, so these faces have the same color. The two other faces, $\{1,2,a\}$ and $\{1,2,b\}$, must both have the other color by the two-of-each-color condition. Varying $a,b$ shows that all four triangles $\{1,2,a\}$ with $a\in R$ have a common color. Their disjoint complements, the four faces of the tetrahedron on $R$, therefore all have the opposite color. This contradicts the same tetrahedron condition.

Relabeling twice by $(12)$ is the identity. Since no division is fixed, this relabeling partitions the six divisions into three orbits of size two and swaps the members of each orbit.

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of S₆, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303; linked arXiv version, §1.2, p. 2 (the two triangle-coloring conditions and the cycle type of the image of $(12)$).
