# Recovering the ideal spanned by all but one local generator

Let $R$ be a commutative local ring. Suppose $I=(a_1,\ldots,a_k)$ needs at least $k$ generators, with $k\geq2$. Put $I'=(a_1,\ldots,a_{k-1})$. For a finitely generated ideal $J$, if $J\subseteq I'$ and $J+(a_k)=I$, then $J=I'$. Here the displayed generators of $I$ attain its minimum number of generators. No Noetherian hypothesis on the local ring is required.

## Depends on

- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md), applied to an ideal as an $R$-module.

## Proof depends on

- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Unit determinant of the local generator replacement matrix](unit-determinant-of-local-generator-replacement-matrix.md)

## Expansion

From $J+(a_k)=I$, write each $a_i$ with $i<k$ as a multiple of $a_k$ plus an element of $J$. Express those elements of $J$ in the first $k-1$ generators to obtain a coefficient matrix $M$. The coefficient congruences and determinant expansion show that $\det(M)$ is a unit. The remaining step is to spell out the Cramer identity expressing each $\det(M)a_i$ as an $R$-linear combination of the entries of $M(a_1,\ldots,a_{k-1})^{\mathsf T}$, all of which lie in $J$.

## Sources

- N. Epstein and J. Shapiro, [*A Dedekind–Mertens theorem for power series rings*](https://arxiv.org/pdf/1402.1100v2), arXiv:1402.1100v2 (8 October 2014), §2, Lemma 2.5, p. 4; its determinant argument ends on p. 5. Published in *Proceedings of the American Mathematical Society* 144 (2016), 917–924.
