# Transfer of the joint law of the state and the Itô equation terms

Let $b,\sigma:\mathbb R\to\mathbb R$ be Borel. For $i=1,2$, let $X^i$ be a continuous adapted real process and $B^i$ a standard real Brownian motion relative to the same filtration as $X^i$. The two pairs may live on different filtered probability spaces. Each filtration is right-continuous and its initial $\sigma$-algebra contains all subsets of null sets. Suppose $(X^1,B^1)$ and $(X^2,B^2)$ have the same law on $W^2$, where $W=C([0,\infty),\mathbb R)$ carries the Borel $\sigma$-algebra for locally uniform convergence.

Suppose that for $i=1$, almost surely for every $t\ge0$,

$$
\int_0^t \bigl(|b(X^i_s)|+\sigma(X^i_s)^2\bigr)\,ds<\infty.
$$

Then the same integrability condition holds for $i=2$. Moreover, the following triples of processes have the same law on $W^3$ for $i=1$ and $i=2$:

$$
\left(X^i,\quad \int_0^\cdot b(X^i_s)\,ds,\quad \int_0^\cdot\sigma(X^i_s)\,dB^i_s\right).
$$

The stochastic integral is the continuous [localized Itô integral](../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md) on the respective filtered space.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Adapted real process](../markov-properties-and-paths-of-brownian-motion/markov-property-of-processes-with-independent-in/bm-adapted.md)
- [Brownian motion relative to a filtration](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Joint law on rectangles](../../distributions/distribution-functions/joint-law-of-two-random-variables/map-prod-mk-apply-prod.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Localized Itô integral and integrals up to stopping times](../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)

## Proof depends on

- [Convergence of truncations](../it-integral/tendsto-integrand-dist-truncation.md)
- [Convergence of the delayed averages](../it-integral/tendsto-integrand-dist-delayed-average.md)
- [Difference isometry](../it-integral/ito-integral-isometry-sub.md)
- [Continuous modification of the Itô integral](../it-integral/ito-integral-continuous-modification.md)

## Sources

- M. Barczy, Z. Li and G. Pap, *Yamada–Watanabe results for stochastic differential equations with jumps*, International Journal of Stochastic Analysis (2015), article 460472. Numbering follows [arXiv:1312.4485v3](https://arxiv.org/abs/1312.4485v3), Definition 3.1, Lemma A.4 (pp. 36–37) and the tuples (A.1)–(A.2) on p. 31, in the scalar case with continuous paths, time-independent coefficients and no jump input.
- E. Theewis, *The Yamada–Watanabe–Engelbert theorem for SPDEs in Banach spaces*, Electronic Journal of Probability (2026). Numbering follows [arXiv:2502.00189v4](https://arxiv.org/abs/2502.00189v4), Lemmas 2.2 and 3.3 and Corollary 3.9, especially the separate measurable representations of the drift and stochastic integral on p. 24, with real state and noise and $T=\infty$.
