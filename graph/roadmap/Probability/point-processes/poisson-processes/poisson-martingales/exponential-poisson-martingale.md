# Exponential Poisson martingale

Let $N=(N_t)_{t\ge0}$ be a Poisson process of rate $r>0$ on a probability space, with measurable count coordinates and natural filtration $\mathcal F_t=\sigma(N_u:0\le u\le t)$. For every $\theta\in\mathbb R$, the process

$$
 Z_t=\exp\bigl(\theta N_t-rt(e^\theta-1)\bigr)
$$

is a mean-one martingale: it is adapted and integrable, $\mathbb E Z_t=1$, and $\mathbb E[Z_t\mid\mathcal F_s]=Z_s$ almost surely for $0\le s\le t$.

## Depends on

- [Poisson process](../is-poisson-process.md)
- [Natural filtration of a process](../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [A future Poisson increment is independent of the natural past](poisson-future-increment-independent-of-past.md)

## Proof

Apply the Poisson weighted sum to $n\mapsto e^{\theta n}$. The absolutely convergent exponential series gives $\mathbb E e^{\theta D}=\exp(\mu(e^\theta-1))$ for $D\sim\operatorname{Poisson}(\mu)$. At $\mu=r(t-s)$ this normalizes the independent factor from time $s$ to time $t$ to mean one. At a single time the same formula gives integrability and the stated mean. In Wellner's centered convention $M_t=N_t-rt$, the exponent is $\theta M_t-rt(e^\theta-1-\theta)$, which simplifies to the one above.

## Sources

- Lorenzo Naranjo, *Stochastic Foundations for Finance*, [Poisson Processes](https://lorenzonaranjo.com/class-materials/stochastic-processes/notes/poisson-processes.html), “Martingales of the Poisson Process”, third result and its proof.
- Jon A. Wellner, *Statistics 522, Problem Set 4 Solutions* (13 February 2020), problem 2, equations (1)–(3) and the subsequent calculation, <https://sites.stat.washington.edu/jaw/COURSES/520s/522/PROBSETS.522.20/sol.ps4.20.pdf>.
- Mathlib, [Poisson integrability criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Poisson/Basic.lean#L75 "ProbabilityTheory.integrable_poissonMeasure_iff") and [Poisson weighted-sum formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Poisson/Basic.lean#L103 "ProbabilityTheory.integral_poissonMeasure'").
