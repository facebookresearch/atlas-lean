# Weak Birch and Swinnerton-Dyer conjecture

The weak Birch and Swinnerton-Dyer conjecture asserts that for every elliptic curve $E$ over $\mathbb{Q}$, the algebraic Mordell–Weil rank $\operatorname{rk} E(\mathbb{Q})$ equals the analytic order of vanishing of $L(E, s)$ at $s = 1$.

**Conjecture (Weak Birch and Swinnerton-Dyer).** Let $E$ be an elliptic curve over $\mathbb{Q}$, and let $L(E, s)$ be the entire analytic continuation of its Hasse–Weil $L$-function to $\mathbb{C}$. Then the Mordell–Weil rank of $E(\mathbb{Q})$ equals the order of vanishing of $L(E, s)$ at the central point $s = 1$:

$$
\operatorname{rk} E(\mathbb{Q}) = \operatorname{ord}_{s = 1} L(E, s).
$$

In particular, $E(\mathbb{Q})$ is infinite if and only if $L(E, 1) = 0$.

## Expansion

This is an open conjecture (one of the Clay Millennium Prize Problems). Known partial results include:

- analytic rank $0$ and $1$: proved by combining modularity (Wiles, Taylor–Wiles, Breuil–Conrad–Diamond–Taylor), nonvanishing of quadratic twists (Bump–Friedberg–Hoffstein, Murty–Murty), the Gross–Zagier–Zhang height formula, and Kolyvagin's Euler system;
- complex multiplication curves in analytic rank $0$: proved earlier by Coates–Wiles (1977) and sharpened by Rubin (1987, 1991);
- converse theorems in algebraic rank $0$ and $1$ under local hypotheses: Skinner–Urban (2014) and Skinner (2020);
- statistical results showing a positive proportion of curves have rank $0$ or rank $1$ and satisfy weak BSD: Bhargava–Shankar (2015) and Bhargava–Skinner (2014).

The general case $\operatorname{ord}_{s = 1} L(E, s) \ge 2$ remains open.

Wiles formulates the conjecture using an [incomplete $L$-series](incomplete-elliptic-curve-l-series.md), omitting the Euler factors at primes dividing twice the discriminant of the chosen Weierstrass cubic (introduction, PDF pp. 1–2). In that formulation, [central nonvanishing implies rank zero](rank-zero-from-central-nonvanishing.md). The [Gross–Zagier–Kolyvagin rank-one implication](../../rank-eq-one-of-simple-zero-l-series.md) covers the simple-zero case (Wiles, §2, PDF pp. 3–4).

## Depends on

- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for the algebraic rank $\operatorname{rk} E(\mathbb{Q})$
- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for the entire continuation of $L(E, s)$ to $\mathbb{C}$

## Proof depends on

- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for the Mordell–Weil rank
- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for analytic continuation and the central point $s = 1$
- [Modularity of elliptic curves over $\mathbb{Q}$](../../../../AlgebraicGeometry/elliptic-curves/modularity-of-elliptic-curves-over-q.md), providing modularity of every elliptic curve over $\mathbb{Q}$

## Sources

- B. J. Birch and H. P. F. Swinnerton-Dyer, [*Notes on elliptic curves. II*](https://doi.org/10.1515/crll.1965.218.79), J. Reine Angew. Math. 218 (1965), 79–108, §1.
- Andrew Wiles, [*The Birch and Swinnerton-Dyer Conjecture*](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf), in *The Millennium Prize Problems*, Clay Mathematics Institute / AMS, 2006, pp. 31–44, introduction.
- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Appendix C, Conjecture C.16.5(a), p. 452.
