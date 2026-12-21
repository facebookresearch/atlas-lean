# Watanabe's martingale characterization of the Poisson process

A simple counting process whose compensator is a deterministic continuous function is a Poisson process with that mean measure and independent increments.

**Theorem (Watanabe's characterization).** Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\Pr)$ be a filtered probability space and $N$ an $(\mathcal F_t)$-adapted counting process with $N_0=0$, right-continuous paths, and jumps of size one. Let $\Lambda:[0,\infty)\to[0,\infty)$ be continuous and nondecreasing with $\Lambda(0)=0$. If $N_t-\Lambda(t)$ is an $(\mathcal F_t)$-martingale, then $N$ is a Poisson process with mean measure $d\Lambda$, and for all $s<t$ the increment $N_t-N_s$ is independent of $\mathcal F_s$ with Poisson law of mean $\Lambda(t)-\Lambda(s)$. More generally, if $N$ has a continuous $(\mathcal F_t)$-compensator $A$ with $A_\infty=\infty$, then $N$ time-changed by the inverse of $A$ is a unit-rate Poisson process.

## Expansion

Apply the change-of-variables formula for finite-variation processes to exp(iu N_t + (1 - e^{iu}) Lambda(t)) and show it is a martingale under the hypothesis. Deduce the conditional characteristic function of increments given the past, which identifies the Poisson law and independence. For the time-change statement, use the optional stopping theorem at the inverse of the compensator.

## Depends on

- [Poisson process](../poisson-processes/is-poisson-process.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Change-of-variables formula for semimartingales with jumps](../../stochastic-calculus/it-s-formula/change-of-variables-formula-for-semimartingales-with-jumps.md)
- [Optional stopping for right-continuous martingales](../../martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [Independent Poisson increments of the counting process](../poisson-processes/has-law-count-increments.md)

## Sources

- S. Watanabe, On discontinuous additive functionals and Levy measures of a Markov process, Japanese Journal of Mathematics 34 (1964), 53-70, <https://doi.org/10.4099/jjm1924.34.0_53>.
- P. Bremaud, Point Processes and Queues: Martingale Dynamics, Springer (1981), Chapter II, <https://doi.org/10.1007/978-1-4684-9477-8>.
