# Stopping a square-integrable Itô integral

Let $B$ be a standard real Brownian motion adapted to a filtration $(\mathcal F_t)$ on a probability space $(\Omega,\mathcal F,\mathbb P)$. For each $s\ge 0$, assume that $(B_{s+u}-B_s)_{u\ge 0}$ is independent of $\mathcal F_s$.

Fix $0<T<\infty$. Let $K$ be an adapted real process on $[0,T]$ that is jointly measurable and is a limit of bounded elementary integrands in $L^2(du\otimes\mathbb P)$. Write $J$ for a continuous version of the Itô integral of $K$ against $B$.

For every $(\mathcal F_t)$-stopping time $\sigma$ with values in $[0,T]$,

$$J_\sigma=\int_0^T K_u\mathbf 1_{\{u\le\sigma\}}\,dB_u\qquad\text{almost surely}.$$

## Depends on

- [Real Brownian motion](../../construction-of-brownian-motion/real-brownian-motion/real-brownian-motion-brownian-finite-dimensional.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Itô-approximable process](../is-ito-approximable.md)
- [Itô integral process](../ito-integral-2.md)
- [Continuous modification of the Itô integral](../ito-integral-continuous-modification.md)

## Proof depends on

- [Itô integral of an elementary integrand](../ito-integral.md)
- [Agreement with the elementary integral](../ito-integral-to-process-ae-eq.md)
- [Convergence to the $L^2$ Itô integral](../tendsto-to-l2-ito-integral.md)
- [Itô integral process is a version of the $L^2$ integral](../ito-integral-ae-eq.md)
- [Dominated convergence for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Itô isometry for Itô-approximable integrands](../integrand-dist-eq-dist-sq-ito-integral-l.md)
- [Martingale property of the Itô integral](../martingale-ito-integral-2.md)
- [Square integrability of the Itô integral](../mem-lp-ito-integral.md)
- [Doob's $L^2$ maximal inequality in continuous time](../../../martingales/doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md)

## Sources

- S. P. Lalley, [*Notes on the Itô Calculus*](https://www.stat.uchicago.edu/~lalley/Courses/385/ItoIntegral.pdf), University of Chicago, Statistics 385, November 14, 2016, §1.2, (7) and Theorem 1, pp. 4–6 (the class $\mathcal V_T$ and the continuous version), and §1.4, Proposition 6, (15), p. 9 (finite horizon).
- S. P. Lalley, [*Brownian Motion*](https://www.stat.uchicago.edu/~lalley/Courses/385/BrownianMotion.pdf), University of Chicago, Statistics 385, Fall 2016, §1.1, Definition 1, p. 2, and §2.1, Definition 3, p. 11 (Brownian motion and the filtration).
