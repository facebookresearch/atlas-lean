# Coefficient congruences for replacing a minimal local generator

**Lemma (Epstein and Shapiro, §2, proof of Lemma 2.5, p. 4).** Let $R$ be a commutative local ring with maximal ideal $\mathfrak m$. Let $a_1,\ldots,a_k$ be a generating list of minimum length for an ideal $I$ of $R$, with $k\ge 2$. Fix $1\le i<k$. If $b,r_1,\ldots,r_{k-1}\in R$ satisfy

$$
a_i=b a_k+\sum_{j=1}^{k-1}r_j a_j,
$$

then $b\in\mathfrak m$, $r_i-1\in\mathfrak m$, and $r_j\in\mathfrak m$ for every $1\le j<k$ with $j\ne i$.

**Proof.** Subtract $a_i$ to get a relation among the $k$ generators. If any coefficient in that relation were a unit, one could solve for the corresponding generator in terms of the others, contradicting the minimum length. Every coefficient therefore belongs to $\mathfrak m$, the ideal of nonunits.

## Depends on

- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)

## Sources

- N. Epstein and J. Shapiro, [*A Dedekind–Mertens theorem for power series rings*](https://arxiv.org/pdf/1402.1100v2), arXiv:1402.1100v2 (8 October 2014), §2, proof of Lemma 2.5, p. 4, the coefficient comparison before the matrix is introduced. Published in *Proceedings of the American Mathematical Society* 144 (2016), 917–924.
