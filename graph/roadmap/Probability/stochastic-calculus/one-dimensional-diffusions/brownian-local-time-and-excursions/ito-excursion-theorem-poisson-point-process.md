# Itô's theorem on the Poisson point process of Brownian excursions

The Brownian excursion point process $(s, e_s)_{s > 0}$ is a Poisson point process on $(0, \infty) \times U$ with intensity $ds \otimes n(de)$, with Itô's $\sigma$-finite excursion measure $n$.

Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion with $B_0 = 0$ and excursion point process $\mathcal{N} = \sum_{s > 0 : \tau_s > \tau_{s-}} \delta_{(s, e_s)}$ on $(0, \infty) \times U$. Then there exists a unique $\sigma$-finite measure $n$ on $(U, \mathcal{U})$, called **Itô's excursion measure**, such that $\mathcal{N}$ is a Poisson random measure on $(0, \infty) \times U$ with intensity measure $\operatorname{Leb}_{(0, \infty)} \otimes n$, and $n$ is symmetric under sign reflection $e \mapsto -e$.

## Depends on

- [Brownian excursion space and excursion point process](ito-excursion-point-process.md)
- [Poisson random measure with σ-finite intensity](../../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)

## Proof depends on

- [Strong Markov property of Brownian motion](../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md)
- [Inverse Brownian local time as a $1/2$-stable subordinator](inverse-local-time-as-half-stable-subordinator.md)
- [Brownian excursion space and excursion point process](ito-excursion-point-process.md)
- [Poisson random measure with σ-finite intensity](../../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter XII, Section 2, Theorem 2.4 and Section 4, Theorem 4.2 (pp. 481–496).
- K. Itô, *Poisson point processes attached to Markov processes*, Proc. Sixth Berkeley Symp. Math. Statist. Probab. Vol. 3 (1972), 225–239.
