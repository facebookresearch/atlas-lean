# Unit determinant of the local generator replacement matrix

**Lemma (Epstein and Shapiro, §2, proof of Lemma 2.5, pp. 4–5).** Let $R$ be a commutative local ring and let $a_1,\ldots,a_k$ be a generating list of minimum length for an ideal $I$ of $R$, with $k\ge 2$. Suppose that for each $1\le i<k$ there are coefficients $b_i,r_{i1},\ldots,r_{i,k-1}\in R$ satisfying

$$
a_i=b_i a_k+\sum_{j=1}^{k-1}r_{ij}a_j.
$$

Then the determinant of the $(k-1)\times(k-1)$ matrix $M=(r_{ij})_{1\le i,j<k}$ is a unit of $R$.

**Proof.** Write $\mathfrak m$ for the maximal ideal of $R$. The coefficient congruences give $r_{ii}\equiv 1\pmod{\mathfrak m}$ and $r_{ij}\in\mathfrak m$ for $i\ne j$. In the Leibniz expansion, every nonidentity permutation moves some index, so its term has an off-diagonal factor and belongs to $\mathfrak m$. The identity term is the product of the diagonal entries and is congruent to $1$ modulo $\mathfrak m$. Thus $\det(M)$ lies outside $\mathfrak m$ and is a unit.

## Depends on

- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)

## Proof depends on

- [Coefficient congruences for replacing a minimal local generator](coefficient-congruences-for-local-generator-replacement.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Sources

- N. Epstein and J. Shapiro, [*A Dedekind–Mertens theorem for power series rings*](https://arxiv.org/pdf/1402.1100v2), arXiv:1402.1100v2 (8 October 2014), §2, proof of Lemma 2.5, pp. 4–5, the coefficient comparison and determinant expansion. Published in *Proceedings of the American Mathematical Society* 144 (2016), 917–924.
