# Time consistency of the martingale displacement interpolation

In the setting of the [martingale Benamou–Brenier problem](martingale-benamou-brenier-problem.md), with $\mu, \nu$ in convex order with finite second moments, for $s, t, \lambda \in [0, 1]$ with $s < t$,

$$\big[[\mu, \nu]^M_s, [\mu, \nu]^M_t\big]^M_\lambda = [\mu, \nu]^M_{(1-\lambda)s + \lambda t}, \qquad (t - s)\,MT(\mu, \nu)^2 = MT\big([\mu, \nu]^M_s, [\mu, \nu]^M_t\big)^2.$$

## Depends on

- [The martingale Benamou–Brenier problem and stretched Brownian motion](martingale-benamou-brenier-problem.md)

## Proof depends on

- [Static and dynamic martingale Benamou–Brenier problems](static-and-dynamic-martingale-benamou-brenier-problems.md)

## Proof route

A dynamic programming principle splits the value of the dynamic problem at intermediate times: restricted to $[s, t]$ and rescaled in time, the stretched Brownian motion from $\mu$ to $\nu$ is optimal between its marginals at $s$ and $t$, and uniqueness in law identifies it with the stretched Brownian motion between those marginals; the scaling identity follows from Brownian scaling of the objective.

## Sources

- J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, "Martingale Benamou–Brenier: a probabilistic perspective", *The Annals of Probability* 48(5):2258–2289, 2020, <https://doi.org/10.1214/20-AOP1422>, read from arXiv:1708.04869v2, the copy that the second author links for this article on his publication page <https://www.mat.univie.ac.at/~mathias/>: Section 1.2, Theorem 1.7; Section 2, Lemma 2.4 and Proposition 2.5.
