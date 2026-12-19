# Radial approximation by concentric ball indicators

Let $n\ge1$ and let $K:\mathbb R^n\to[0,\infty)$ be Lebesgue integrable, with $K(y)=h(|y|)$ for a nonincreasing function $h:[0,\infty)\to[0,\infty)$. There is a sequence of finite sums

$$
S_j=\sum_{i=1}^{N_j}c_{j,i}\mathbf 1_{B(0,r_{j,i})},\qquad
0<c_{j,i}<\infty,\quad 0<r_{j,i}<\infty,
$$

such that $0\le S_1\le S_2\le\cdots\le K$ and $S_j(y)\to K(y)$ for Lebesgue-almost every $y$. Here $B(0,r)$ is the open Euclidean ball centered at the origin, $\mathbf 1$ denotes an indicator, and $N_j=0$ permits the zero sum.

## Depends on

- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Approximation of nonnegative measurable functions by simple functions](../../approximation-by-simple-functions/exists-monotone-tendsto.md): ordinary simple approximation does not specify the shapes of the level sets.
- [The standard simple approximations converge uniformly where the function is bounded](../../approximation-by-simple-functions/eapprox-sub-lt-of-le.md): use the nested finite sets of rational levels in the standard approximations.
- [Monotonicity of the integral](../../nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Integral of a constant on a set](../../nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [Haar measure of a dilate](../../../haar-measure/haar-measure-of-a-dilate.md)
- [Countable subadditivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Expansion

Supply the ball form of the approximation used in Theorem 3.13, p. 66. Control the radii of positive superlevel sets by integrability. Handle empty levels and levels consisting only of the origin. Track monotonicity after replacing the nested level sets by their interiors, and isolate the countably many null spheres on which the values may differ.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026 (PDF of 2 April 2026), [§3.3, proof of Theorem 3.13, p. 66](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=69), finite ball sums and the subsequent increasing simple approximation. The proof does not spell out the choice of balls at jump radii.
- Mathlib, [`MeasureTheory.Measure.addHaar_sphere`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L527-L530) for the null boundaries, including radius zero.
