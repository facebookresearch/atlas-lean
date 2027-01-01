# The three-dimensional Bessel diffusion with entrance at zero

For every $x\ge0$, the three-dimensional Bessel process started at $x$ is
a continuous strong Markov diffusion on $[0,\infty)$ with zero as an entrance
boundary. Its law is the unique Borel law on $C([0,\infty),[0,\infty))$,
with uniform convergence on compact intervals, satisfying the following
conditions for the coordinate process $X$.

1. Almost surely $X_0=x$ and $X_t>0$ for every $t>0$. In particular, a path
   started at zero enters the interior immediately, and a path started in the
   interior never reaches zero.
2. For every real $u\in C_c^2((0,\infty))$, the process

    $$
    u(X_t)-u(x)-\int_0^t Lu(X_s)\,ds,\qquad t\ge0,
    $$

    is a martingale for the natural filtration of $X$. Here $u$ is twice
    continuously differentiable with compact support in the interior,
    $Lu(y)=\tfrac12 u''(y)+u'(y)/y$ for $y>0$, and $u(0)=Lu(0)=0$.

The entrance condition is part of the characterization. The interior tests
alone leave the behavior of a process started at zero unspecified.

## Depends on

- [Three-dimensional Bessel process](three-dimensional-bessel-process.md)
- [Natural filtration of a process](../../markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md)
- [Backward generator of a one-dimensional diffusion](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/diffusion-generator.md)
- [Martingale problems](../../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)

## Proof depends on

- [Strong Markov property of the three-dimensional Bessel process](strong-markov-property-of-the-three-dimensional-bessel-process.md)
- [Interior generator of the three-dimensional Bessel process](interior-generator-of-the-three-dimensional-bessel-process.md)
- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Independent real Brownian motions on a finite product space](../../coalescing-brownian-paths/of-product.md)
- [Optional stopping for right-continuous martingales](../../../martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md)
- [Evaluations generate the Borel σ-algebra of continuous maps](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/borel-sigma-algebra-of-continuous-maps.md)

## Expansion

Check that the radius avoids zero at all positive times, including for $x=0$.
Verify uniqueness of the path law using the interior martingales on compact
intervals away from zero, and justify passage to initial time zero. The
Revuz and Yor reference below remains unverified.

## Sources

The references below concern the radial and diffusion descriptions. The
entrance and uniqueness assertions in this martingale formulation are
derived here.

- J. Pitman and M. Yor, *Decomposition at the maximum for excursions and bridges of one-dimensional diffusions*, in *Itô's Stochastic Calculus and Probability Theory* (N. Ikeda, S. Watanabe, M. Fukushima and H. Kunita, eds.), Springer (1996), 293–310, Section 3.1, equation (23) with $\delta = 3$ (the $\mathrm{BES}(\delta)$ process as a diffusion on $[0, \infty)$ with this generator, and for integer $\delta$ as the radial part of a $\delta$-dimensional Brownian motion), and Section 2.4 (the three-dimensional Bessel process as Brownian motion on $[0, \infty)$ conditioned to approach $\infty$ before $0$, through Doob's $h$-transforms), authors' copy: [PDF](https://www.stat.berkeley.edu/~pitman/agreement.pdf).
- L. C. G. Rogers, *Williams' characterisation of the Brownian excursion law: proof and applications*, Séminaire de Probabilités XV, Lecture Notes in Mathematics 850, Springer (1981), 227–250, [Numdam](http://www.numdam.org/item/SPS_1981__15__227_0/), Section 3, equations (24)–(26) (pp. 238–239), where three-dimensional Bessel processes are identified by this generator.
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter XI, Section 1 (not read; unverified).
