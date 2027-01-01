# Truncated first moment of a Lévy process

Let $X$ be a real Lévy process starting at zero with generating triplet
$(b,A,\nu)$ for the truncation $x\mathbf 1_{\{|x|\le1\}}$. Write

$$
v=\int_{|x|\le1}x^2\,\nu(dx),\qquad \lambda=\nu\{x:|x|>1\}.
$$

For every $t>0$,

$$
\mathbb E\min(1,|X_t|)
\le (|b|+\lambda)t+\left(1+\frac{A+v}{2}\right)\sqrt t.
$$

In particular this expectation is $O(\sqrt t)$ as $t\downarrow0$.
No moment of the sizes of the jumps larger than one is required.

## Depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Multivariate Lévy–Khintchine representation and uniqueness of the generating triplet](levy-khintchine-uniqueness-and-multivariate.md): the unit cutoff fixes $b$ and makes $v$ and $\lambda$ finite.
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Lévy–Itô path decomposition](levy-ito-path-decomposition.md): the centered Brownian and compensated small-jump terms have second moments $tA$ and $tv$.
- [Brownian motion with drift and diffusion matrix](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/brownian-motion-with-drift-and-diffusion-matrix.md): item 4 with zero drift and diffusion coefficient $\sqrt A$ gives variance $tA$ from time zero.
- [Poisson random measure of jumps of a Lévy process](poisson-random-measure-of-levy-jumps.md): item 1: count jumps with $|x|>1$ in $(0,t]$.
- [Poisson random measure with σ-finite intensity](poisson-random-measure-with-sigma-finite-intensity.md): item 1: the expected count is $t\lambda$.
- [Factorial moments of the Poisson law](../../distributions/discrete/poisson-laws-and-binomial-thinning/moments-kernels-and-identifiability-of-the-poiss/factorial-moments-of-the-poisson-law.md): $k=1$: a Poisson variable has expectation equal to its mean.
- [Lebesgue measure of a half-open interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md): the time interval $(0,t]$ has length $t$.
- [Outer measure of a Cartesian rectangle](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/rectangle-product-measure.md): $(\mathrm{Leb}\otimes\nu)((0,t]\times\{|x|>1\})=t\lambda$.
- [Triangle inequality for pseudometric distance](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md): bound the absolute value of the sum when there is no large jump.
- [Monotonicity of the integral almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): integrate the almost sure bound by the count and the remaining terms.
- [Additivity and positive homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md): integrate the sum of the nonnegative terms and their constant multiples.
- [Integral of a constant on a set](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): integrate the deterministic terms on the whole probability space.

## Expansion

Formalize the bound using the jump count rather than the absolute value of
the compound Poisson sum, including the cases $A=0$ or $\lambda=0$.

## Sources

Derived from the Lévy–Itô decomposition and the intensity of the jump measure.
