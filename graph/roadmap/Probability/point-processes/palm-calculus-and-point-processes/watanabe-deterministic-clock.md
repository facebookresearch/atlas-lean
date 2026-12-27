# Watanabe's characterization for a deterministic clock

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\Pr)$ be a filtered probability space and $N$ an adapted counting process with $N_0=0$, right-continuous paths and unit jumps. Let $\Lambda:[0,\infty)\to[0,\infty)$ be continuous and nondecreasing with $\Lambda(0)=0$. Suppose $N_t-\Lambda(t)$ is an $(\mathcal F_t)$-martingale.

The target is to establish that $N$ is a Poisson process with mean measure $d\Lambda$: for every $0\le s<t$, the increment $N_t-N_s$ is independent of $\mathcal F_s$ and has the Poisson law of mean $\Lambda(t)-\Lambda(s)$.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Poisson law as a probability measure](../../central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Change-of-variables formula for semimartingales with jumps](../../stochastic-calculus/it-s-formula/change-of-variables-formula-for-semimartingales-with-jumps.md)
- [Characteristic function of a Poisson law](../../central-limit-theorems/poisson-limit-theorem/char-fun-poisson-prob-measure.md)
- [Characteristic functions determine finite measures](../../characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md)
- [Martingales under the usual augmentation](../../martingales/stopping-times-and-martingale-problems/martingales-and-martingale-problems-are-preserve.md)

## Expansion

- A source for the full deterministic-clock statement, including clocks that are not absolutely continuous.
- Exponential martingales for counting processes with a deterministic continuous compensator.
- Conditional characteristic functions given $\mathcal F_s$ and independence from the entire past.
- The flat-clock case $\Lambda(t)=\Lambda(s)$.

## Sources

- S. Watanabe, *On discontinuous additive functionals and Lévy measures of a Markov process*, Japanese Journal of Mathematics 34 (1964), [pp. 53–70](https://www.jstage.jst.go.jp/article/jjm1924/34/0/34_0_53/_article/-char/en) (not read; unverified).
- P. Brémaud, *Point Processes and Queues: Martingale Dynamics*, Springer (1981), Chapter II (not read; unverified).
