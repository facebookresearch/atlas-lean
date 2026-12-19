# Cauchy estimate and tail comparison for the truncated Brownian chaos

Use the [good-event cutoffs](jego-brownian-chaos-good-events.md) for Brownian motion in a bounded simply connected domain $D$ with starting point $x_0\in D$, fixed $0<\gamma<2$ and fixed $\varepsilon_0$. For Borel $A\subseteq D$ and $b\in\mathbb R$, take the upper slope $\widehat\gamma>\gamma$ sufficiently close to $\gamma$. Then $\widetilde\nu_\varepsilon^\gamma(A\times(b,\infty))$ is Cauchy in $L^2$ as $\varepsilon\downarrow0$, and

$$
\lim_{\varepsilon\downarrow0}\mathbb E_{x_0}\!\left[\left(\widetilde\nu_\varepsilon^\gamma(A\times(b,\infty))-e^{-\gamma b}\widetilde\nu_\varepsilon^\gamma(A\times(0,\infty))\right)^2\right]=0.
$$

For the exponential cutoff with terminal-window parameter $M$, the mixed comparison satisfies

$$
\limsup_{\varepsilon\downarrow0}\mathbb E_{x_0}\!\left[\left(\frac{\widetilde\mu_\varepsilon^\gamma(A)}{\sqrt{2\pi}\,\gamma}-\widetilde\nu_\varepsilon^\gamma(A\times(0,\infty))\right)^2\right]\le p(M),\qquad p(M)\longrightarrow0\quad(M\to\infty).
$$

The last estimate removes the terminal window only after the small-radius limit; it does not assert that the exponential cutoff is Cauchy in $L^2$ at each fixed $M$.

## Depends on

- [Good-event cutoffs for Brownian multiplicative chaos](jego-brownian-chaos-good-events.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Second-moment bounds for the truncated Brownian chaos masses](jego-truncated-brownian-chaos-second-moments.md)
- [Second Ray–Knight theorem for Brownian local time at inverse local time](../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/ray-knight-second-theorem.md)

## Expansion

State the conditioned radial-excursion comparison of Lemma 5.1 and the finite-scale Bessel tail and exponential-weight asymptotics of Lemma 5.2. Record the separated-pair computation and the near-diagonal control used to integrate it as both radii go to zero.

## Sources

- A. Jego, *Planar Brownian motion and Gaussian multiplicative chaos*, Ann. Probab. 48 (2020), 1597–1643, <https://doi.org/10.1214/19-AOP1399>; locators in the [author version](https://arxiv.org/abs/1812.01903v2), §5, Proposition 5.1, (5.1)–(5.2), pp. 26–27; Lemmas 5.1–5.2 and proof, pp. 27–31; Appendices A–B.
