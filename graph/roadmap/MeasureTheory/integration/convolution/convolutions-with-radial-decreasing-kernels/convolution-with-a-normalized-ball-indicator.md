# Convolution with a normalized ball indicator

Write $B(x,r)$ for the open Euclidean ball and $|B(x,r)|$ for its Lebesgue volume. Let $f\in L^1(\mathbb R^n)$ be real-valued and put $K=\mathbf1_{B(0,1)}/|B(0,1)|$. For $t>0$ its dilation $K_t(y)=t^{-n}K(y/t)$ is $\mathbf1_{B(0,t)}(y)/|B(0,t)|$. For every $x\in\mathbb R^n$,

$$
(f*K_t)(x)=\int_{\mathbb R^n}f(y)K_t(x-y)\,dy
=\frac{1}{|B(x,t)|}\int_{B(x,t)} f(y)\,dy.
$$

The $L^1$ norm of $f*K_t$ is at most $\|f\|_1$ for every $t>0$, and $(f*K_t)(x)\to f(x)$ as $t\downarrow0$ for Lebesgue-almost every $x$. At every $x$ one has

$$
\sup_{t>0}|(f*K_t)(x)|\le Mf(x),\qquad
Mf(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|f(y)|\,dy.
$$

## Depends on

- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Mollifier Rescaled](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/mollifier-rescaled.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)
- [Bochner integral](../../nonnegative-lebesgue-integral/lebesgue-integral/integral.md): for real-valued integrable functions this is the signed Lebesgue integral.
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Mollification](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/mollification.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): translation and dilation identify the normalized kernel on the ball of radius $t$.
- [Norm of an integral](../../nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): bounds the absolute value of an average by the average of $|f|$.
- [Integrability of the convolution integrand](../integrability-of-the-convolution-integrand/integrable-comp-sub-mul-of-integrable-fi.md): for each fixed center the bounded indicator kernel times the integrable datum is absolutely integrable. The linked product-space result, applied to the absolute datum and the ball kernel, supplies joint integrability for the norm estimate.
- [Product integral as an iterated integral](../../product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): integration of the positive majorant gives the $L^1$ bound: each translate of the ball kernel has integral one.
- [Lebesgue differentiation theorem for doubling measures](../../../differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md): centered ball averages converge almost everywhere; open and closed Euclidean balls have the same integrals since their boundary has Lebesgue measure zero.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§3.2, Example 3.10, p. 64](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=67); [§3.1, Theorem 3.4, p. 60](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=63) and [§2.3, Theorem 2.24, p. 46](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=49). For the open/closed-ball identification in that comparison, pinned Mathlib proves [nullity of a positive-radius sphere for additive Haar measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L519-L525).
