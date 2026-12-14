# Compensated Poisson martingale

Let $N=(N_t)_{t\ge0}$ be a [Poisson process](../is-poisson-process.md) of rate $r>0$ on a probability space, with measurable count coordinates, and let $\mathcal F_t=\sigma(N_u:0\le u\le t)$ be its [natural filtration](../../../stochastic-calculus/blumenthal-zero-one-law/natural-filtration.md). Then the real-valued process $M_t=N_t-rt$ is a martingale for $(\mathcal F_t)$: $M_t$ is integrable and $\mathcal F_t$-measurable for each $t$, and the [conditional expectation](../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md) satisfies $\mathbb E[M_t\mid\mathcal F_s]=M_s$ almost surely whenever $0\le s\le t$.

## Sources

- Lorenzo Naranjo, *Stochastic Foundations for Finance*, [Poisson Processes](https://lorenzonaranjo.com/class-materials/stochastic-processes/notes/poisson-processes.html), “Martingales of the Poisson Process”, item (i) and its proof.
- R. Durrett, *Essentials of Stochastic Processes*, second-edition manuscript, <https://services.math.duke.edu/~rtd/EOSP/EOSP2E.pdf>, §2.2, Lemmas 2.2 and 2.6 and Theorem 2.7, pp. 81–82, for the law of a Poisson increment, its mean and its independence from the observed past.
