# Every affine curve has a realization that is regular at infinity

Let $k$ be algebraically closed and let $D$ be an integral domain of Krull dimension one that is finitely generated as a $k$-algebra. Then there are $N\ge1$ and an irreducible affine curve $X\subseteq\mathbb A_k^N$ with $k[X]\cong D$ as $k$-algebras such that, for the closure $\bar X$ of $X$ in $\mathbb P_k^N$, the local ring $\mathcal O_{\bar X,p}$ is regular at every point $p\in\bar X\setminus X$.

More precisely, let $v_1,\dots,v_s$ be the places of $\operatorname{Frac}(D)$ over $k$ at infinity for $D$. For every sufficiently large $n$ the vector space $\{f\in D:\operatorname{ord}_{v_i}(f)\ge-n\text{ for all }i\}$ has finite dimension, and for every basis $1,t_1,\dots,t_N$ of it the elements $t_1,\dots,t_N$ generate $D$ and define such a curve.

## Depends on

- [Finitely generated algebra](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md)
- [Affine coordinate ring](../../../../AlgebraicGeometry/varieties-and-projective-geometry/affine-varieties-and-polynomial-maps/regular-functions-on-algebraic-sets/affine-coordinate-ring.md)
- [Regular local ring](../../../local-rings/regular-local-rings/regular-local-ring.md)
- [Places at infinity of the coordinate ring of an affine curve](places-at-infinity-of-an-affine-curve-ring.md), for the notion
- [Order of an element at a place](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/ord.md)

## Proof depends on

- [Functions with prescribed orders at the places at infinity of a curve ring](functions-with-prescribed-orders-at-infinity.md), item 1
- [Boundary points of a projective closure and places at infinity](boundary-points-and-places-at-infinity.md)
- [Riemann-Roch spaces are finite-dimensional](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/finite-dimensional-l-space.md)
- [Curve function fields over a perfect field](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/curve-function-fields-from-a-transcendental-elem/is-curve-over-of-transcendental-of-perfe.md), and every place of such a field has degree one when $k$ is algebraically closed (`AlgebraicCurve.IsCurveOver.deg_eq_one_of_isAlgClosed` in the library)
- [Finiteness of the relative normalization](../../../../AlgebraicGeometry/schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/finite.md), for the integral closure of the local ring at a boundary point
- [Nakayama's lemma for maps onto a finite module](../../../local-rings/nakayama-surjectivity-criterion.md), for the finite normalization of the local ring at a boundary point

## Expansion

A good expansion shows that the linear forms given by the functions with a pole of order $n$ at one place separate the boundary points, and that a quotient of two such forms has order one at the place over a boundary point. Then the local ring at this point is the valuation ring of the place.

## Sources

- Dario Spirito, [*The reciprocal complement of a curve*](https://doi.org/10.1007/s10231-025-01617-5), *Annali di Matematica Pura ed Applicata* (4) **205** (2026), no. 2, 683–688, with locators for [arXiv:2501.10094v1](https://arxiv.org/abs/2501.10094v1), pp. 1–3, for realizations and regularity at infinity only.

The construction and its proof are derived here.
