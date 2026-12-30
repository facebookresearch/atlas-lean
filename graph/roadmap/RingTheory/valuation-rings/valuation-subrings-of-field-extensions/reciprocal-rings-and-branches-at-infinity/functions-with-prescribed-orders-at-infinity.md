# Functions with prescribed orders at the places at infinity of a curve ring

Let $k$ be algebraically closed and let $D$ be an integral domain of Krull dimension one that is finitely generated as a $k$-algebra. Let $v_1,\dots,v_s$ be the [places at infinity](places-at-infinity-of-an-affine-curve-ring.md) for $D$, that is, the places of $\operatorname{Frac}(D)$ over $k$ whose valuation ring does not contain $D$, and write $\operatorname{ord}_i$ for the order at $v_i$.

1. For every sufficiently large integer $n$ and every $i$ there are $f,g\in D$ with $\operatorname{ord}_i(f)=-n$ and $\operatorname{ord}_i(g)=-n+1$, such that $\operatorname{ord}_j(f)>-n$ and $\operatorname{ord}_j(g)\ge-n$ for all $j\ne i$.
2. If $s\ge2$, then for every $i$ there is a nonzero $f\in D$ with $\operatorname{ord}_i(f)>0$.

## Depends on

- [Places at infinity of the coordinate ring of an affine curve](places-at-infinity-of-an-affine-curve-ring.md)
- [Order of an element at a place](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/ord.md)

## Proof depends on

- [Valuation rings of one-variable function fields are PIDs](../../is-principal-ideal-ring-of-finite-dimens.md)
- [Curve function fields over a perfect field](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/curve-function-fields-from-a-transcendental-elem/is-curve-over-of-transcendental-of-perfe.md), and every place of such a field has degree one when $k$ is algebraically closed (`AlgebraicCurve.IsCurveOver.deg_eq_one_of_isAlgClosed` in the library)
- [Riemann–Roch theorem over a perfect field](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/lpolynomial/the-riemann-roch-theorem-for-the-function-field/riemann-roch.md)
- [Riemann's equality in large degree](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/lpolynomial/ell-eq-degree-add-one-sub-genus-ff-of-ri.md)
- The integral closure of a subring of a field is the intersection of the valuation rings of the field that contain it (Mathlib, `iInf_valuationSubring_superset`).

## Expansion

A good expansion takes functions with a pole at a single place at infinity from Riemann's equality. They are integral over $D$, so a common denominator moves all their powers into $D$.

## Sources

- Dario Spirito, [*The reciprocal complement of a curve*](https://doi.org/10.1007/s10231-025-01617-5), *Annali di Matematica Pura ed Applicata* (4) **205** (2026), no. 2, 683–688, with locators for [arXiv:2501.10094v1](https://arxiv.org/abs/2501.10094v1), pp. 1–3, for the rings, the valuations and the role of the points at infinity only.

The statement and its proof are derived here.
