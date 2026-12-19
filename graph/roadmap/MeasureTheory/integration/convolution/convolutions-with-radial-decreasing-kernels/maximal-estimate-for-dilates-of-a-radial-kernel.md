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

- [Maximal estimate for finite sums of ball indicators](maximal-estimate-for-finite-sums-of-ball-indicators.md): apply first to bounded truncations of the absolute input.
- `MeasureTheory.Measure.addHaar_sphere`: in positive dimension each boundary sphere is null, including the radius-zero sphere $\{0\}$.
- [Countable subadditivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md): combine the exceptional spheres over all stages.
- [Haar measure of a dilate](../../../haar-measure/haar-measure-of-a-dilate.md): the exceptional set for kernel approximation remains null after any fixed dilation.
- [Monotone convergence theorem with suprema](../../monotone-convergence-theorem/lintegral-i-sup.md): passes from nonnegative radial step kernels to the integral against $|f(x-\cdot)|$.
- [Norm of an integral](../../nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): at absolute convergence, the nonnegative integral bounds the absolute signed convolution.

## Expansion

For $n\ge1$, justify increasing almost-everywhere approximation by finite nonnegative sums of indicators of concentric open balls. Allow an extended radial profile singular at zero. Control the radii of positive levels by integrability and handle empty levels, singleton levels and the boundaries of closed levels. Verify that taking interiors preserves the nesting needed for monotonicity. The simple approximation in the cited proof does not by itself establish this open-ball construction. Treat $n=0$ separately on the one-point space, where the singleton is not null.

For each fixed $x$ and $t$, pass from the finite sums to the kernel and from bounded truncations to the extended input using nonnegative integrals. Keep the null set for the kernel separate from the quantifiers over points and scales. Treat zero mass when $Mf(x)=\infty$ and distinguish a defined extended signed integral from the case of two infinite parts. The norm bound for Bochner integrals only covers the absolutely integrable case.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026 (PDF of 2 April 2026), [§3.3, Theorem 3.13 and its proof, pp. 65–66](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=68); [§2.1, Definition 2.1 and Remarks 2.2(1)–(2), pp. 33–34](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=36) for the centered maximal function, and [§3.1, Definition 3.1 and the integrability convention, pp. 57–58](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=60). See also [Remark 3.2, p. 57](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=60) for measurability at a fixed point. The treatment of an undefined signed integral and the zero-mass case is not explicit in Theorem 3.13.
- Mathlib, [`MeasureTheory.lintegral_congr_ae`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean#L277-L278) for replacing a nonnegative integrand almost everywhere.
- Mathlib, [`MeasureTheory.Measure.addHaar_sphere`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L527-L530) for the null boundaries, including radius zero.
