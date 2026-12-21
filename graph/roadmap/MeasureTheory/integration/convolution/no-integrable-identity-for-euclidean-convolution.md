# No integrable identity for Euclidean convolution

For $n\ge1$, there is no real $\phi\in L^1(\mathbb R^n)$ such that for every real $f\in L^1(\mathbb R^n)$ one has

$$
 (\phi*f)(x)=f(x)\quad\text{for Lebesgue-almost every }x\in\mathbb R^n,
 \qquad (\phi*f)(x)=\int_{\mathbb R^n}\phi(x-y)f(y)\,dy.
$$

Thus the convolution algebra of Lebesgue-integrable functions on Euclidean space has no multiplicative identity. Equality here is equality of $L^1$ classes, not equality of arbitrarily chosen pointwise representatives. The convolution of two arbitrary integrable functions need be defined by an absolutely convergent integral only almost everywhere; the particular unit-ball test has an everywhere-defined convolution.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [The space $L^p$ of a measure](../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Almost everywhere](../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Lebesgue measure under an invertible affine map](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/map-affine-equiv-volume.md): dilation and translation give positive volume to every Euclidean ball of positive radius.
- [Convolution of an integrable and a bounded function is uniformly continuous](uniform-continuity-of-convolutions/uniform-continuous-convolution-integrabl.md): apply this endpoint to the proposed $L^1$ identity and the bounded Borel indicator of the open unit ball. The indicator is also integrable, so the identity would make this continuous output equal to it almost everywhere.
- [The Euclidean unit ball has finite volume](../../../Analysis/convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/volume-unit-ellipsoid-lt-top.md) and [The Euclidean unit ball has positive volume](../../../Analysis/convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/volume-unit-ellipsoid-pos.md): the indicator is integrable, and every nonempty Euclidean open ball has positive volume by scaling and translation.
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md): this continuous function must equal one throughout the open ball and zero throughout the open exterior, since full-measure subsets are dense on both sides. The values cannot meet continuously at the sphere.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§3.2, opening nonexistence assertion, p. 62](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=65), and [the unit-ball indicator argument, p. 63](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=66); [§3.1, Definition 3.1, p. 57](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=60) (Lebesgue convolution).
