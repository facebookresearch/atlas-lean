# Boundary points of a projective closure and places at infinity

Let $k$ be algebraically closed and let $X\subseteq\mathbb A_k^N$ be an irreducible affine curve with coordinate ring $D=k[X]$ and function field $F=\operatorname{Frac}(D)$. Let $\bar X$ be the closure of $X$ in $\mathbb P_k^N$, let $B_X=\bar X\setminus X$, and let $\nu:Y\to\bar X$ be the normalization of $\bar X$, a normal projective curve with function field $F$. For a closed point $y\in Y$ the local ring $\mathcal O_{Y,y}$ is a subring of $F$.

1. The map $y\mapsto\mathcal O_{Y,y}$ is a bijection from $\nu^{-1}(B_X)$ onto the set of the valuation rings $\mathcal O_v$ of the places $v$ of $F$ over $k$ at infinity for $D$, that is, with $D\not\subseteq\mathcal O_v$. In particular $|\nu^{-1}(B_X)|$ depends only on the $k$-algebra $D$.
2. If the local ring $\mathcal O_{\bar X,p}$ is regular for every $p\in B_X$, then $\nu$ restricts to a bijection $\nu^{-1}(B_X)\to B_X$, and $\mathcal O_{\bar X,\nu(y)}=\mathcal O_{Y,y}$ for every $y\in\nu^{-1}(B_X)$.

## Depends on

- [Affine coordinate ring](../../../../AlgebraicGeometry/varieties-and-projective-geometry/affine-varieties-and-polynomial-maps/regular-functions-on-algebraic-sets/affine-coordinate-ring.md)
- [Places at infinity of the coordinate ring of an affine curve](places-at-infinity-of-an-affine-curve-ring.md), for the notion
- [Regular local ring](../../../local-rings/regular-local-rings/regular-local-ring.md)

## Proof depends on

- [Valuation rings of one-variable function fields are PIDs](../../is-principal-ideal-ring-of-finite-dimens.md)
- [Intermediate rings above a valuation subring are valuation subrings](../valuation-overrings.md)
- [Localization at a height-one prime is a DVR](../../discrete-valuation-rings-at-height-one-primes/is-discrete-valuation-ring-of-height-eq.md), for the local rings of $Y$ at closed points
- [A unique lift over every valuation ring](../../../../AlgebraicGeometry/schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/the-valuative-lifting-criterion/a-unique-lift-over-every-valuation-ring.md): a proper morphism satisfies this valuative criterion (`AlgebraicGeometry.IsProper.eq_valuativeCriterion` in Mathlib), which gives the point of $Y$ that belongs to a place
- [Curve function fields over a perfect field](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/curve-function-fields-from-a-transcendental-elem/is-curve-over-of-transcendental-of-perfe.md), and every place of such a field has degree one when $k$ is algebraically closed (`AlgebraicCurve.IsCurveOver.deg_eq_one_of_isAlgClosed` in the library), so that the values of functions at a place lie in $k$

## Expansion

A good expansion adds definition pages for the projective closure of an affine curve, the local ring of a projective curve at a point, and the normalization of a projective curve. It then finds the image of a place in $\bar X$ by dividing the homogeneous coordinates by one of least order.

## Sources

- Dario Spirito, [*The reciprocal complement of a curve*](https://doi.org/10.1007/s10231-025-01617-5), *Annali di Matematica Pura ed Applicata* (4) **205** (2026), no. 2, 683–688, with locators for [arXiv:2501.10094v1](https://arxiv.org/abs/2501.10094v1), pp. 1–3, for realizations, regularity at infinity and the branches over the boundary points.

The statement in terms of places and its proof are derived here.
