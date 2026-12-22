# Squared compensated Poisson martingale

Let $N=(N_t)_{t\ge0}$ be a Poisson process of rate $r>0$ on a probability space, with measurable count coordinates. Use its natural filtration $\mathcal F_t=\sigma(N_u:0\le u\le t)$ and put $M_t=N_t-rt$, taking counts in $\mathbb R$. Then $Q_t=M_t^2-rt$ is a martingale: it is adapted and integrable, and $\mathbb E[Q_t\mid\mathcal F_s]=Q_s$ almost surely for $0\le s\le t$.

## Depends on

- [Poisson process](../is-poisson-process.md)
- [Natural filtration of a process](../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [A future Poisson increment is independent of the natural past](poisson-future-increment-independent-of-past.md)

## Proof

Index shifts in the Poisson weighted sums give first moment $\mu$ and second factorial moment $\mu^2$ at parameter $\mu$, hence variance $\mu$. This makes $M_t$ square-integrable. In the square of $M_s+(M_t-M_s)$ the conditional cross term vanishes by centering and independence, and the centered increment contributes conditional second moment $r(t-s)$.

## Sources

- Lorenzo Naranjo, *Stochastic Foundations for Finance*, [Poisson Processes](https://lorenzonaranjo.com/class-materials/stochastic-processes/notes/poisson-processes.html), “Martingales of the Poisson Process”, second result and its proof.
- Jon A. Wellner, *Statistics 522, Problem Set 4 Solutions* (13 February 2020), problem 2, <https://sites.stat.washington.edu/jaw/COURSES/520s/522/PROBSETS.522.20/sol.ps4.20.pdf>.
- Mathlib, [Poisson integrability criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Poisson/Basic.lean#L75 "ProbabilityTheory.integrable_poissonMeasure_iff") and [Poisson weighted-sum formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Poisson/Basic.lean#L103 "ProbabilityTheory.integral_poissonMeasure'").
