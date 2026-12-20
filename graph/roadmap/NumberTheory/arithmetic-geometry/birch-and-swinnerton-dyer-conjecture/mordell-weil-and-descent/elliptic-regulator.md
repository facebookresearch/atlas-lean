# Elliptic regulator of an elliptic curve over a number field

The elliptic regulator $R_{E/K}$ of an elliptic curve $E$ over a number field $K$ is the Gram determinant of the Néron–Tate height pairing on a $\mathbb{Z}$-basis of the free part $E(K)/E(K)_{\mathrm{tors}}$, with $R_{E/K} = 1$ when the rank is zero.

Let $K$ be a number field and let $E$ be an elliptic curve over $K$ of Mordell–Weil rank $r = \operatorname{rk} E(K)$. Choose points $P_1, \dots, P_r \in E(K)$ whose images form a $\mathbb{Z}$-basis of the free abelian group $E(K)/E(K)_{\mathrm{tors}}$. The **elliptic regulator** of $E/K$ is the positive real number

$$
R_{E/K} = \det\bigl(\langle P_i, P_j \rangle_E\bigr)_{1 \le i, j \le r} \qquad (r \ge 1),
$$

with the empty-determinant convention $R_{E/K} = 1$ when $r = 0$, where $\langle \cdot, \cdot \rangle_E$ is the Néron–Tate height pairing.

Any other choice of $\mathbb{Z}$-basis of $E(K)/E(K)_{\mathrm{tors}}$ differs by a unimodular matrix $U \in \mathrm{GL}_r(\mathbb{Z})$ (and torsion shifts, which lie in the kernel of the pairing), transforming the Gram matrix $G$ to $U^T G U$ with $\det(U^T G U) = (\det U)^2 \det G = \det G$. By positive definiteness of the Néron–Tate pairing on $E(K) \otimes_{\mathbb{Z}} \mathbb{R}$, $R_{E/K}$ is well defined and strictly positive.

## Depends on

- [Canonical Néron–Tate height and bilinear height pairing on an elliptic curve](neron-tate-height-pairing.md), for the Néron–Tate height pairing $\langle \cdot, \cdot \rangle_E$
- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for the Mordell–Weil rank $r$
- [Mordell Weil](../../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/mordell-weil.md), for finite generation of $E(K)$

## Proof depends on

- [Positive definiteness of the Néron–Tate height pairing](positive-definiteness-of-neron-tate-pairing.md), for strict positivity of the Gram determinant
- [Mordell Weil](../../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/mordell-weil.md), showing $E(K)/E(K)_{\mathrm{tors}} \cong \mathbb{Z}^r$

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter VIII, §9, p. 253 (the regulator, with $R = 1$ for rank $0$, and Corollary VIII.9.7 for its positivity).
