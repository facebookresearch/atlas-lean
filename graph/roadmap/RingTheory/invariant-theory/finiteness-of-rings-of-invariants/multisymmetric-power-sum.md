# Multisymmetric power sum

Let $A$ be a commutative ring with identity and let $d,r\ge 1$. Set $B=A[y_1,\ldots,y_r]$ and $P=A[x_{ij}:1\le i\le d,\ 1\le j\le r]$. Identify the tensor product $B^{\otimes_A d}$ of $d$ copies of $B$ with $P$ by sending $y_j$ in factor $i$ to $x_{ij}$. For $\alpha\in\mathbb N^r$, with zero allowed in each coordinate, put $y^\alpha=\prod_{j=1}^r y_j^{\alpha_j}$. The multisymmetric power sum $p_\alpha$ is the image of the sum over the $d$ tensor positions, placing $y^\alpha$ in the chosen position and $1$ in the other positions. The sum counts positions even when their tensors coincide. Equivalently,

$$
p_\alpha=\sum_{i=1}^d\prod_{j=1}^r x_{ij}^{\alpha_j}.
$$

It is fixed by simultaneous permutation of the rows in all columns.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Symmetric group: the group of permutations of a set](../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Fixed points of an action](../../../GroupTheory/permutation-groups/group-actions/fixed-points-of-an-action.md)

## Proof depends on

None.

## Sources

- David Rydh, "A minimal set of generators for the ring of multisymmetric functions", Annales de l’Institut Fourier 57 (2007), 1741–1769, doi:10.5802/aif.2312; arXiv:0710.0470v1, (6.5), p. 12; tensor and shuffle conventions in (3.3)–(3.4), p. 7.
