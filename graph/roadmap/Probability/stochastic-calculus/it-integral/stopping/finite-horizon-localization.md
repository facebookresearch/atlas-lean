# Stabilization of Itô integrals on a finite horizon

Let $B$ be a standard real Brownian motion adapted to a filtration $(\mathcal F_t)$ on a probability space $(\Omega,\mathcal F,\mathbb P)$. For each $s\ge 0$, assume that $(B_{s+u}-B_s)_{u\ge 0}$ is independent of $\mathcal F_s$.

Fix $0<T<\infty$. Let $H$ be a real $(\mathcal F_t)$-progressive process on $[0,T]$ with $\int_0^T H_s^2\,ds<\infty$ almost surely. For each integer $n\ge 1$, set

$$\rho_n=T\wedge\inf\left\{t\in[0,T]:\int_0^t H_s^2\,ds\ge n\right\},\qquad H^{(n)}_s=H_s\mathbf 1_{\{s\le\rho_n\}},$$

where $\inf\varnothing=+\infty$. Each $H^{(n)}$ is adapted and Itô-approximable on $[0,T]$: it is jointly measurable and is a limit of bounded elementary integrands in $L^2(ds\otimes\mathbb P)$.

Let $J^{(n)}$ be a continuous version of the Itô integral of $H^{(n)}$ against $B$. Almost surely,

$$J^{(m)}_{t\wedge\rho_n}=J^{(n)}_t\qquad(1\le n\le m,\ 0\le t\le T).$$

Almost surely there is an integer $N\ge 1$ such that for all $n\ge N$, $\rho_n=T$ and $J^{(n)}_t=J^{(N)}_t$ for every $t\in[0,T]$. The limit $t\mapsto\lim_{n\to\infty}J^{(n)}_t$ is almost surely continuous on $[0,T]$.

## Depends on

- [Real Brownian motion](../../construction-of-brownian-motion/real-brownian-motion/real-brownian-motion-brownian-finite-dimensional.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Filtrations, progressive processes and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Itô-approximable process](../is-ito-approximable.md)
- [Itô integral process](../ito-integral-2.md)
- [Continuous modification of the Itô integral](../ito-integral-continuous-modification.md)

## Proof depends on

- [Adaptedness of the ordinary time integral](../../ordinary-integrals-of-progressive-processes/adapted-time-integral.md)
- [Monotone convergence for nonnegative functions](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Dominated convergence for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Density of elementary integrands](../is-ito-approximable-of-is-progressive.md)
- [Stopping a square-integrable Itô integral](stopping-rule.md)

## Sources

- S. P. Lalley, [*Notes on the Itô Calculus*](https://www.stat.uchicago.edu/~lalley/Courses/385/ItoIntegral.pdf), University of Chicago, Statistics 385, November 14, 2016, §1.2, (7) and Theorem 1, pp. 4–6, and §1.5, (17)–(18), Proposition 7 and its proof, p. 10 (finite horizon, including the consistency identity and stabilization).
- S. P. Lalley, [*Brownian Motion*](https://www.stat.uchicago.edu/~lalley/Courses/385/BrownianMotion.pdf), University of Chicago, Statistics 385, Fall 2016, §1.1, Definition 1, p. 2, and §2.1, Definition 3, p. 11 (Brownian motion and the filtration).
