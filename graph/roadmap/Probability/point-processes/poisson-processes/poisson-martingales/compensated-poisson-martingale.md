# Compensated Poisson martingale

Let $N=(N_t)_{t\ge0}$ be a Poisson process of rate $r>0$ on a probability space, with measurable count coordinates, and let $\mathcal F_t=\sigma(N_u:0\le u\le t)$. Then the real-valued process $M_t=N_t-rt$ is a martingale for $(\mathcal F_t)$: $M_t$ is integrable and $\mathcal F_t$-measurable for each $t$, and $\mathbb E[M_t\mid\mathcal F_s]=M_s$ almost surely whenever $0\le s\le t$.

## Depends on

- [Poisson process](../is-poisson-process.md)
- [Natural filtration of a process](../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [A future Poisson increment is independent of the natural past](poisson-future-increment-independent-of-past.md)

## Proof

Multiplying the Poisson mass at $n$ by $n$ and shifting the index gives a finite mean equal to the parameter. By independence from the past, the conditional mean of $N_t-N_s$ given $\mathcal F_s$ is $r(t-s)$, which cancels the deterministic increment of $rt$.

## Sources

- Lorenzo Naranjo, *Stochastic Foundations for Finance*, [Poisson Processes](https://lorenzonaranjo.com/class-materials/stochastic-processes/notes/poisson-processes.html), “Martingales of the Poisson Process”, first result and its proof.
- Mathlib, [Poisson integrability criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Poisson/Basic.lean#L75 "ProbabilityTheory.integrable_poissonMeasure_iff") and [Poisson weighted-sum formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Poisson/Basic.lean#L103 "ProbabilityTheory.integral_poissonMeasure'").
