# Inverse-distance moment from ambient ball growth

Let $E$ be a finite-dimensional real inner-product space with its Borel sigma-algebra, and let $L$ be a nonempty affine subspace of dimension $j$ in $E$. Fix a positive integer $m$, real $H,R>0$, and real $\beta>j+m$. Let $\mu$ be a measure supported in $\overline B(z,R)$ for $z\in E$, satisfying $\mu(\overline B(x,r))\le H r^\beta$ for all $x\in E$ and $r>0$. No separate finiteness or positive ambient dimension assumption is imposed. Write

$$
J_j=1+3^j2^\beta\frac{m}{\beta-j-m}.
$$

Then $\operatorname{dist}(x,L)>0$ for $\mu$-almost every $x$, and the nonnegative extended integral satisfies

$$
\int \operatorname{dist}(x,L)^{-m}\,d\mu(x)\le J_j H R^{\beta-m}.
$$

Here the inverse is in the extended nonnegative reals; at zero its value is $+\infty$.

## Depends on

- [Ambient closed-ball growth of a measure](ambient-ball-growth.md)
- [Finite dimensionality](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [The distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md)

## Proof depends on

- [Ambient ball growth bounds mass near an affine plane](ambient-affine-tube.md)
- [Layer-cake formula for powers](../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md)

## Sources

- [Definition of the coefficient and ambient growth](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L20-L29)
- [Normalized tube-to-inverse-moment estimate](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L126-L168)
- [Mass bound, scaled tube estimate and `ambient_inverse_moment`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L273-L333)
- [Proposition 3.2, p. 8, (13), and the layer-cake calculation under its stated parameter restrictions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=8) (accompanying preprint, 27 September 2026).
