# Maximal estimate for finite sums of ball indicators

Let $n\ge1$ and let $f:\mathbb R^n\to\mathbb R$ be Lebesgue measurable and integrable in absolute value on every compact set. For an open Euclidean ball $B(x,r)$ write $|B(x,r)|$ for its Lebesgue volume. Put

$$
Mf(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|f(z)|\,dz.
$$

Let $S=\sum_{i=1}^N c_i\mathbf 1_{B(0,r_i)}$, with finitely many positive real coefficients and radii. For every $x\in\mathbb R^n$ and $t>0$,

$$
\int_{\mathbb R^n}t^{-n}S(y/t)|f(x-y)|\,dy
\le \left(\sum_{i=1}^N c_i|B(0,r_i)|\right) Mf(x)
=\|S\|_1 Mf(x).
$$

Here $\mathbf 1$ denotes an indicator, $\|S\|_1=\int S$, and the empty sum is zero, with $0\cdot\infty=0$.

## Depends on

- [Mollifier Rescaled](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/mollifier-rescaled.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)
- [Centered maximal function on Euclidean space](../../../../Analysis/harmonic-analysis/real-variable-methods/sobolev-regularity-of-maximal-functions/centered-maximal-function-on-euclidean-space.md)

## Proof depends on

- [Additivity and positive homogeneity of the integral](../../nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md)
- [Integral of a constant on a set](../../nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): each ball indicator contributes its volume to the mass of a radial step kernel.
- [Haar measure of a dilate](../../../haar-measure/haar-measure-of-a-dilate.md): the dilation factor $t^{-n}$ cancels the volume factor $t^n$.
- [Lebesgue measure under an invertible affine map](../../../../Probability/distributions/continuous/multivariate-normal-distribution/gaussian-density/map-affine-equiv-volume.md): use the reflection and translation $y\mapsto x-y$.
- [Convolution with a normalized ball indicator](convolution-with-a-normalized-ball-indicator.md): for each summand, first restrict the input to the ball $B(x,tr_i)$ so that it is globally integrable.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026 (PDF of 2 April 2026), [§3.3, first part of the proof of Theorem 3.13, p. 66](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=69), the estimate with the absolute value inside the integral and the mass of the finite sum; [§2.1, Definition 2.1 and Remarks 2.2(1)–(2), pp. 33–34](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=36) for the maximal function.
