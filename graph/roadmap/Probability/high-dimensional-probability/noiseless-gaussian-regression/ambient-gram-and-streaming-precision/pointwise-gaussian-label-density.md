# A pointwise Gaussian-smoothed density for every full-rank array

Let $d,m\ge1$ and $p\ge2$ be integers, and let $\beta>m+p-2$ and $H,R>0$. Let $\mu$ be a finite Borel measure on Euclidean $\mathbb R^d$, with support in the closed ball $\overline B(z,R)$ and with

$$
\mu(\overline B(x,r))\le H r^\beta\qquad(x\in\mathbb R^d,\ r>0).
$$

Write $\gamma_m$ for the law of $m$ independent standard Gaussian rows in $\mathbb R^d$, $\nu=\gamma_m\otimes\operatorname{vol}_m$, and $\eta$ for the pushforward of $\gamma_m\otimes\mu$ by $(A,s)\mapsto(A,As)$, where $(As)_i=\langle A_i,s\rangle$. In particular, $\eta$ is a finite measure, not necessarily a probability. Define

$$
J_j=1+3^j2^\beta\frac{m}{\beta-j-m},\qquad
B=(2\pi)^{-m(p-1)/(2p)}H R^{\beta-m(1-1/p)}\left(\prod_{j=0}^{p-2}J_j\right)^{1/p}.
$$

Assume additionally $d\ge2$, $m<d$ and $\mu\ll\sigma_d$, where $\sigma_d$ is normalized surface measure on the unit sphere, regarded as an ambient measure. For $\delta>0$, let $g_\delta$ be the Lebesgue density of $N(0,\delta^2 I_m)$ on $\mathbb R^m$ and put $F_\delta(A,y)=\int g_\delta(y-As)\,d\mu(s)$.

Define $F^\sharp(A,y)$ to be the real limit of $F_{1/j}(A,y)$ along natural $j\to\infty$ when it exists, and zero otherwise. The formal sequence uses the totalized real inverse at $j=0$, which does not affect the limit. Then $F^\sharp$ is jointly measurable and nonnegative. For every full-row-rank $A$, $F^\sharp(A,\cdot)\,\operatorname{vol}_m=A_\#\mu$, with a label-null exception allowed for identifying a density at a fixed $A$. Moreover $\eta=F^\sharp\nu$, $F^\sharp$ agrees $\nu$-almost everywhere with every other nonnegative measurable real density of $\eta$, and

$$
\int (F^\sharp)^p\,d\nu\le B^p.
$$

## Depends on

- [Sphere Law](../sphere-law.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Ambient closed-ball growth of a measure](ambient-ball-growth.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [The multivariate Gaussian density](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Proof depends on

- [Exact Gaussian projection density under ambient ball growth](exact-density.md)
- [The Gaussian kernel is a radial mixture of uniform ball densities](gaussian-uniform-ball-mixture.md)
- [Full-row-rank projections of spherical measures are absolutely continuous](full-row-rank-spherical-projection.md)
- [Lebesgue differentiation theorem for doubling measures](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md)

## Expansion

State the almost-everywhere convergence of Gaussian regularization to the fiber density for a fixed array whose label law is absolutely continuous. State the joint almost-everywhere convergence of the Gaussian fiber averages along reciprocal natural bandwidths and identification of the resulting real-limit version with any nonnegative measurable joint density. The source prerequisites include `ae_tendsto_GaussianRegularization`, `pointwiseDensity_fiber`, `ae_tendsto_fiberGaussian` and `pointwiseDensity_ae_eq`.

## Sources

- [Real-limit-or-zero definition, measurability and nonnegativity](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/PointwiseDensity.lean#L18-L76)
- [Convergence and identification of the density for each full-rank array](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/FiberDensity.lean#L67-L105)
- [Joint almost-everywhere equality with an arbitrary density](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/DensityUniqueness.lean#L36-L89)
- [Selected properties and proof `pointwise_density`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/PointwiseMain.lean#L50-L121)
- [Proposition A.5, pp. 29–30, (65)–(66)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=29) (accompanying preprint, 27 September 2026).
