# Positive definiteness of the Néron–Tate height pairing

For an elliptic curve $E$ over a number field $K$, the $\mathbb{R}$-bilinear extension of the Néron–Tate height pairing to $E(K) \otimes_{\mathbb{Z}} \mathbb{R}$ is positive definite, and $\hat{h}_E(P) = 0$ on $E(K)$ exactly at torsion points.

Let $K$ be a number field and let $E$ be an elliptic curve over $K$. By the Mordell–Weil theorem, $E(K)$ is a finitely generated abelian group, so $V = E(K) \otimes_{\mathbb{Z}} \mathbb{R}$ is a finite-dimensional real vector space of dimension $r = \operatorname{rk} E(K)$. Extending the Néron–Tate height pairing $\langle \cdot, \cdot \rangle_E$ by $\mathbb{R}$-bilinearity yields a symmetric bilinear form $\langle \cdot, \cdot \rangle_E \colon V \times V \to \mathbb{R}$ such that:

1. $\langle v, v \rangle_E > 0$ for every nonzero $v \in V$;
2. for every $P \in E(K)$, $\hat{h}_E(P) = 0$ if and only if $P \in E(K)_{\mathrm{tors}}$;
3. for any $P_1, \dots, P_r \in E(K)$ projecting to a $\mathbb{Z}$-basis of $E(K)/E(K)_{\mathrm{tors}}$, the Gram matrix $\bigl(\langle P_i, P_j \rangle_E\bigr)_{1 \le i, j \le r}$ is symmetric positive definite and has strictly positive determinant.

## Proof sketch

Let $q(v) = \frac{1}{2} \langle v, v \rangle_E$ be the quadratic form extending $\hat{h}_E$ to $V$. Because $\hat{h}_E(P) \ge 0$ for all $P \in E(K)$, continuity on $V$ yields $q(v) \ge 0$ for all $v \in V$. By Northcott's finiteness property for the naive height $h_x$ over $K$ and the bounded difference $|\hat{h}_E - \frac{1}{2} h_x| \le C$, the set $\{P \in E(K) : \hat{h}_E(P) \le B\}$ is finite for every $B \in \mathbb{R}$. Thus the image lattice $\Lambda = E(K)/E(K)_{\mathrm{tors}} \subset V$ is discrete in the seminorm $\sqrt{q}$, which forces $\ker(q) = \{0\}$: if a nonzero $v \in V$ had $q(v) = 0$, Minkowski's linear-forms argument (or compactness of a ball around $\mathbb{R}v$) would produce infinitely many lattice points of bounded $q$-value, contradiction. Hence $q$ and $\langle \cdot, \cdot \rangle_E$ are positive definite on $V$.

## Depends on

- [Canonical Néron–Tate height and bilinear height pairing on an elliptic curve](neron-tate-height-pairing.md), for the canonical height $\hat{h}_E$ and bilinear pairing $\langle \cdot, \cdot \rangle_E$
- [Mordell Weil](../../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/mordell-weil.md), for finite generation of $E(K)$
- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for the rank $r = \operatorname{rk} E(K)$

## Proof depends on

- [Canonical Néron–Tate height and bilinear height pairing on an elliptic curve](neron-tate-height-pairing.md), for quadraticity and bounded difference from $h_x$
- [The Néron–Tate height of an abelian variety over a number field](../../../../AlgebraicGeometry/abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md), for Northcott finiteness and the torsion vanishing criterion
- [Mordell Weil](../../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/mordell-weil.md), showing that $E(K)/E(K)_{\mathrm{tors}}$ is a free $\mathbb{Z}$-module of finite rank

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter VIII, §9, Lemma VIII.9.5 and Proposition VIII.9.6, pp. 251–252.
