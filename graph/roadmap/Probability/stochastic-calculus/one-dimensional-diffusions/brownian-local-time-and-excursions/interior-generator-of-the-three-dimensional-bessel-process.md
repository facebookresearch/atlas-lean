# Interior generator of the three-dimensional Bessel process

Let $R$ be the three-dimensional Bessel process started at $x\ge0$. Its
backward generator on $(0,\infty)$ has drift $b(y)=1/y$ and infinitesimal
variance $a(y)=1$ in the following martingale sense.

For each real twice continuously differentiable function $u$ with compact
support in $(0,\infty)$, put

$$
Lu(y)=\tfrac12 u''(y)+\frac{u'(y)}{y}\qquad (y>0).
$$

Extend $u$ and $Lu$ by zero at $0$. Then the process

$$
u(R_t)-u(x)-\int_0^t Lu(R_s)\,ds,\qquad t\ge0,
$$

is a martingale for the natural filtration of $R$. The zero extension concerns
only these test functions and their images. It prescribes no value for $b(0)$.

## Depends on

- [Three-dimensional Bessel process](three-dimensional-bessel-process.md)
- [Natural filtration of a process](../../markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md)
- [Backward generator of a one-dimensional diffusion](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/diffusion-generator.md)
- [Martingale problems](../../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)

## Proof depends on

- [Multidimensional Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Multidimensional Itô formula and covariation](../../it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Itô's formula for continuous semimartingales with bounded derivatives](../../it-s-formula/ito-formula-for-continuous-semimartingales-bound.md)
- [Martingale property for progressive integrands](../../it-integral/martingale-ito-integral-of-is-progressiv.md)
- [First properties of solutions of a martingale problem](../../../markov-chains/martingale-problems/first-properties-of-solutions-of-a-martingale-problem.md)

## Expansion

Check the quadratic variation of the squared radius and the Itô formula for
the norm away from zero. Verify the cutoff near zero, square integrability
of the stochastic integrands on bounded time intervals, and passage to the
filtration of the radius.

## Sources

The [diffusion references](three-dimensional-bessel-diffusion-with-entrance-at-zero.md#sources)
are credited for the radial and generator descriptions. The compactly supported test
function formulation is derived here.
