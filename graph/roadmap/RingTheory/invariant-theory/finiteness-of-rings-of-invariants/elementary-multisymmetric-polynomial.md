# Elementary multisymmetric polynomial

Let $A$ be a commutative ring with identity and let $d,r\ge 1$. Set $B=A[y_1,\ldots,y_r]$ and $P=A[x_{ij}:1\le i\le d,\ 1\le j\le r]$. Identify the tensor product $B^{\otimes_A d}$ of $d$ copies of $B$ with $P$ by sending $y_j$ in factor $i$ to $x_{ij}$. Permuting the tensor factors then acts by permuting rows. For $\alpha\in\mathbb N^r$, where $\mathbb N$ includes zero, put $|\alpha|=\sum_{j=1}^r\alpha_j$. For $|\alpha|\le d$, the elementary multisymmetric polynomial $e_\alpha$ is the image of the sum of simple tensors with exactly $\alpha_j$ entries equal to $y_j$ for each $j$ and every other entry equal to $1$. Each distinct ordering is included once. Put $e_\alpha=0$ when $|\alpha|>d$. Thus $e_\alpha$ is fixed by row permutations and, for independent indeterminates $t_1,\ldots,t_r$, its coordinate formula is

$$
e_\alpha=[t_1^{\alpha_1}\cdots t_r^{\alpha_r}]\prod_{i=1}^d\left(1+\sum_{j=1}^r x_{ij}t_j\right),
$$

where brackets extract the coefficient of the displayed monomial.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Symmetric group: the group of permutations of a set](../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Fixed points of an action](../../../GroupTheory/permutation-groups/group-actions/fixed-points-of-an-action.md)

## Proof depends on

None.

## Sources

- David Rydh, "A minimal set of generators for the ring of multisymmetric functions", Annales de l’Institut Fourier 57 (2007), 1741–1769, doi:10.5802/aif.2312; arXiv:0710.0470v1, (6.4), p. 12; tensor and shuffle conventions in (3.3)–(3.4), p. 7, and (4.9), p. 9.
