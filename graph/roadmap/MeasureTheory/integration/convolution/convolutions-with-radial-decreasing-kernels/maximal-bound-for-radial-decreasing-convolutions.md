# Maximal bound for radial decreasing convolutions

Let $K\in L^1(\mathbb R^n)$ be nonnegative and radial with a nonincreasing profile: its value depends only on $|y|$ and does not increase with $|y|$. Set $K_t(y)=t^{-n}K(y/t)$ for $t>0$ and $a=\|K\|_1$. For a Lebesgue measurable $f:\mathbb R^n\to[-\infty,\infty]$, let

$$
Mf(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|f(z)|\,dz,
$$

where $B(x,r)$ is the open Euclidean ball of volume $|B(x,r)|$. At **every** $x\in\mathbb R^n$, in the extended nonnegative reals,

$$
\sup_{t>0}\int_{\mathbb R^n}K_t(y)|f(x-y)|\,dy\le a\,Mf(x).
$$

Here $0\cdot\infty=0$. At any scale where the signed convolution $(K_t*f)(x)=\int K_t(y)f(x-y)\,dy$ is defined, its absolute value has the same upper bound. In particular, if $Mf(x)<\infty$, all scales are absolutely integrable and $\sup_{t>0}|(K_t*f)(x)|\le a\,Mf(x)$. At a point with $Mf(x)=\infty$, the nonnegative-integral estimate does not assert existence of a signed integral with two infinite parts.

## Depends on

- [Mollifier Rescaled](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/mollifier-rescaled.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Bochner integral](../../nonnegative-lebesgue-integral/lebesgue-integral/integral.md): when $y\mapsto K_t(y)f(x-y)$ is absolutely integrable it gives the signed convolution; no totalized value is used for an undefined signed integral.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Mollification](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/mollification.md): on the whole space this gives the real-valued convolution formula at absolute convergence; the extended nonnegative integral above also covers infinite values.

## Proof depends on

- [Change of variables on an injective differentiable image](../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): a positive multiple of a ball indicator gives a multiple of a centered ball average after substitution.
- [Integral of a constant on a set](../../nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): each ball indicator contributes its volume to the mass of a radial step kernel.
- [Monotone convergence theorem with suprema](../../monotone-convergence-theorem/lintegral-i-sup.md): passes from nonnegative radial step kernels to the integral against $|f(x-\cdot)|$.
- [Norm of an integral](../../nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): at absolute convergence, the nonnegative integral bounds the absolute signed convolution.

## Expansion

Supply the approximation of a nonnegative radial nonincreasing kernel by increasing positive sums of concentric ball indicators up to null sets, as used in Theorem 3.13 (p. 66).

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§3.3, Theorem 3.13 and its proof, pp. 65–66](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=68); [§2.1, Definition 2.1 and Remarks 2.2(1)–(2), pp. 33–34](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=36) for the centered maximal function, and [§3.1, Definition 3.1 and the integrability convention, pp. 57–58](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=60).
