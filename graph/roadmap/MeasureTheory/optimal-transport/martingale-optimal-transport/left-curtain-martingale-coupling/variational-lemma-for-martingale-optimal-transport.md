# The variational lemma for martingale optimal transport

In the setting of the [martingale optimal transport problem](martingale-optimal-transport-problem-and-competitors.md), let $\mu \preceq_C \nu$, let $c$ satisfy the sufficient integrability condition, and let $\pi \in \Pi_M(\mu, \nu)$ be optimal with $\int c\,d\pi < \infty$. Then there is a Borel set $\Gamma$ with $\pi(\Gamma) = 1$ such that for every measure $\alpha$ on $\mathbb R \times \mathbb R$ with finite support contained in $\Gamma$ and every competitor $\alpha'$ of $\alpha$, $\int c\,d\alpha \le \int c\,d\alpha'$.

## Depends on

- [The martingale optimal transport problem and competitors](martingale-optimal-transport-problem-and-competitors.md)

## Proof depends on

- [A dichotomy for subsets of finite products of a probability space](dichotomy-for-subsets-of-finite-products.md)

## Proof route

For each $n$ the proof applies the dichotomy to $(Z, \zeta) = (\mathbb R^2, \pi)$ and the set $M$ of $n$-tuples supporting a measure that has a strictly cheaper competitor. In the first case the complement of the union of the null projections is the required $\Gamma_n$. In the second case it averages, over $\gamma$, the uniform measures $\alpha_p$ on the tuples $p$ and optimal competitors $\alpha'_p$, giving $\omega \le \pi$ and a cheaper competitor $\omega'$, so that $\pi - \omega + \omega'$ is a cheaper martingale plan. The optimal competitors $\alpha'_p$ are chosen to depend measurably on $p$ (for instance through the simplex algorithm). Appendices A and B of the paper give a second, constructive proof.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Lemma 1.11 (stated in Section 1.4) and its proof in Section 3.
