# Sharp smoothed Gaussian projection moment from a Gram bound

Let $E$ be a finite-dimensional real inner-product space, with its Borel sigma-algebra. Fix integers $m\ge1$ and $p\ge1$, real $\beta>m+p-2$, and $H,R>0$. Let $\mu$ be a finite measure on $E$, with support in the closed ball $\overline B(z,R)$ for $z\in E$ and with

$$
\mu(\overline B(x,r))\le H r^\beta\qquad(x\in E,\ r>0).
$$

Let $\phi:\mathbb R\to[0,\infty]$ be measurable with nonnegative Lebesgue integral one. Let $\gamma_m$ be the law of $m$ independent standard Gaussian rows in $E$, let $\nu=\gamma_m\otimes\operatorname{vol}_m$, and write $J_j=1+3^j2^\beta m/(\beta-j-m)$ for $0\le j<p-1$. Put

$$
U_\phi(A,y)=\int\prod_{i=1}^m\phi(y_i-\langle A_i,s\rangle)\,d\mu(s).
$$

Then

$$
\int U_\phi^p\,d\nu\le (2\pi)^{-m(p-1)/2} H^p R^{\beta p-m(p-1)}\prod_{0\le j<p-1}J_j.
$$

All integrals of nonnegative functions are extended. The same scalar smoothing density is used in each label coordinate; it need not be Gaussian. The space $E$ may have dimension zero. For $p=1$, the product on the right is empty and equals one.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Ambient closed-ball growth of a measure](ambient-ball-growth.md)
- [Finite dimensionality](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Inverse Gram-volume moment under bounded-support ball growth](ambient-inverse-gram-moment.md)
- [Square root of the Gram determinant as a product of residual lengths](affine-gram-factorization.md)
- [Density of a nonsingular multivariate Gaussian](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

Separate the normalized replica kernel estimate and the joint replica integral used by `sharp_projectionSmoothing_moment`. The joint replica bound has an arbitrary natural number of differences, including zero, whereas the linked inverse Gram-volume page treats at least two samples.

## Sources

- [The Gaussian comparison through triangular coordinates and the Gaussian peak](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/SharpGaussian.lean#L19-L103)
- [Normalized replica kernel and `sharp_projectionSmoothing_moment` at $p=n+1$](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/SharpGaussian.lean#L129-L195)
- [Use at the selected exponent $p$](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/FiniteDensity.lean#L200-L211)
- [Lemma 3.4, pp. 10–11, for Gaussian smoothing only](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=10) (accompanying preprint, 27 September 2026).
