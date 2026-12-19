# The Plücker shuffle relation for maximal minors

Let $K$ be a field and let $X$ be an $m\times n$ matrix of independent variables over $K$, with $1\le m\le n$. For any list of $m$ column indices write $[j_1,\ldots,j_m]$ for the determinant with all rows in their given order and those columns in the indicated order. The list need not be increasing and indices may repeat.

Let $0\le p<m$ and $1\le q\le m+1$ be integers. Set $t=m-p$ and $s=m-p+q-1$ and suppose $s>m$. Choose lists $a_1,\ldots,a_p$, $b_q,\ldots,b_m$ and $c_1,\ldots,c_s$ in $\{1,\ldots,n\}$; the $a$ or $b$ list may be empty. Then in $K[X]$,

$$
\sum_{\pi}\operatorname{sgn}(\pi)
[a_1,\ldots,a_p,c_{\pi(1)},\ldots,c_{\pi(t)}]\,
[c_{\pi(t+1)},\ldots,c_{\pi(s)},b_q,\ldots,b_m]=0.
$$

The sum ranges over permutations of $\{1,\ldots,s\}$ with $\pi(1)<\cdots<\pi(t)$ and $\pi(t+1)<\cdots<\pi(s)$. The sign is read in $K$.

## Depends on

- [Minors, shapes and standard bitableaux](standard-bitableaux.md)
- [Sign of a permutation of a finite set](../../../../GroupTheory/permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-permutation.md)

## Proof depends on

- [The canonical map into the field of fractions is injective](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md), applied to the polynomial domain $K[X]$ and its fraction field $K(X)$.
- Vanishing of an alternating $s$-linear form on $K(X)^m$ when $s>m$, using vanishing on repeated arguments, not only the sign under transposition (Bruns and Conca, Lemma 1.2, p. 5).
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Expansion

Regard the shuffled columns as vector arguments over the rational function field. Show that the sum is multilinear and alternating, including for repeated columns and in characteristic two. For equal arguments separate shuffles placing them together from those placing them apart. In the latter case pair shuffles by exchanging the positions and reordering each block, tracking both sorting signs. Expand in the coordinate basis, where $s>m$ forces a repetition, and use injectivity to return to the polynomial ring.

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §1, pp. 3–4, for brackets and the reduction to $m\le n$; Lemma 1.2 and its use with $q=p+2$, p. 5.
- Book chapter: [*Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66](https://doi.org/10.1007/978-94-007-1092-4_2) (not read; unverified).
