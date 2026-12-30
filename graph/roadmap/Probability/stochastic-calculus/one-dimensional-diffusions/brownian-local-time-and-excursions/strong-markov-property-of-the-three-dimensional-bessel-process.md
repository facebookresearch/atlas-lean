# Strong Markov property of the three-dimensional Bessel process

For $y\ge0$, let $P_y$ be the law of the norm of three-dimensional Brownian
motion started at $(y,0,0)$. Use the Borel sets of $C([0,\infty),[0,\infty))$
for uniform convergence on compact time intervals.

Let $R$ have law $P_x$ for $x\ge0$ on $(\Omega,\mathcal A,\mathbb P)$, and put
$\mathcal F_t=\sigma(R_s:0\le s\le t)$. Let $T$ be an $[0,\infty]$-valued
stopping time for this filtration with $\mathbb P(T < \infty)>0$. Write
$Q=\mathbb P(\,\cdot\mid T < \infty)$ and let $\mathcal F_T$ consist of the
events $A\in\mathcal A$ with $A\cap\{T\le t\}\in\mathcal F_t$ for every $t\ge0$.

For every Borel set $D$ of paths, $y\mapsto P_y(D)$ is measurable and

$$
Q\big((R_{T+t})_{t\ge0}\in D\mid\mathcal F_T\big)
   =P_{R_T}(D)\qquad Q\text{-almost surely}.
$$

Thus, under $Q$ and conditionally on $R_T$, the future path is independent
of $\mathcal F_T$ and is a three-dimensional Bessel process started at $R_T$.

## Depends on

- [Three-dimensional Bessel process](three-dimensional-bessel-process.md)
- [Natural filtration of a process](../../markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md)
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Three-dimensional Brownian increments at stopping times](three-dimensional-brownian-increments-at-stopping-times.md)
- [Multidimensional Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Tower property of conditional expectation](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)
- [Evaluations generate the Borel σ-algebra of continuous maps](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/borel-sigma-algebra-of-continuous-maps.md)

## Expansion

Check that a stopping time for the radius is a joint Brownian stopping time
in the norm representation. Verify that rotation invariance removes the
direction of the stopped position, including the case $R_T=0$. Check the
conditional independence statement under the probability restricted to finite $T$.

## Sources

The stopping-time identity is derived here from the linked Brownian motion
results and the definition of the Bessel process.
