# Determinant bound for minimal natural solutions of mixed linear systems

Let $r\ge 1$ and $m,p\ge 0$ be integers. Fix $A\in\mathbb{Z}^{m\times r}$, $C\in\mathbb{Z}^{p\times r}$, $b\in\mathbb{Z}^m$, and $d\in\mathbb{Z}^p$. Let $M$ be a real number such that $|\det N|\le M$ for every square submatrix $N$ of the matrix obtained by stacking $C$ below $A$. A square submatrix is formed by selecting equally many distinct rows and columns in their original order; the empty selection is included and has determinant $1$. Set

$$
w=\sum_{i=1}^m |b_i|+\sum_{i=1}^p |d_i|,
$$

with empty sums equal to zero. If $q\in\mathbb{Z}_{\ge 0}^r$ is a componentwise-minimal natural solution of $Ax=b$, $Cx\ge d$, then $q_j\le(w+r)M$ for every $j\in\{1,\ldots,r\}$.

## Depends on

- [Componentwise-minimal natural solution of an integer linear system](componentwise-minimal-natural-solution.md)

## Proof depends on

None.

## Expansion

The source states the bound without a derivation. Split its formalization into a decomposition of the nonnegative feasible polyhedron, determinant estimates for vertices and integral recession generators, and a componentwise-minimality lemma controlling the coefficients of the recession generators.

## Sources

- Artur Jeż, "Recompression: a simple and powerful technique for word equations", arXiv:1203.3705v3 (2014), https://arxiv.org/abs/1203.3705v3; Section 8, Claim 5, attributed there to Joachim von zur Gathen and Malte Sieveking and independently to J. L. Lambert.
