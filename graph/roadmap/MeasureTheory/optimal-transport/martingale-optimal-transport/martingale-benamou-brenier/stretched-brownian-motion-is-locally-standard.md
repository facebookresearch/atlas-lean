# Stretched Brownian motion is standard after conditioning on its start

In the setting of the [martingale Benamou–Brenier problem](martingale-benamou-brenier-problem.md), with $\mu, \nu$ in convex order with finite second moments, let $M^*$ be the stretched Brownian motion from $\mu$ to $\nu$ and let $M^{*,x}$ be $M^*$ conditioned on $M^*_0 = x$. Then for $\mu$-almost every $x$, $M^{*,x}$ is a standard stretched Brownian motion.

## Depends on

- [The martingale Benamou–Brenier problem and stretched Brownian motion](martingale-benamou-brenier-problem.md)

## Proof depends on

- [Static and dynamic martingale Benamou–Brenier problems](static-and-dynamic-martingale-benamou-brenier-problems.md)

## Proof route

By the equivalence of the static and dynamic problems, $M^{*,x}_t = E[\nabla F_x(B_1) \mid \mathcal F^B_t]$ with $\nabla F_x$ the Brenier map from $\gamma^d$ to $\pi^*_x$, where $B_0 = 0$ and $E[\nabla F_x(B_1)] = \int y\,\pi^*_x(dy) = x$; this is a standard stretched Brownian motion from $\delta_x$ to $\pi^*_x$ with $\alpha = \delta_0$, and uniqueness in law of the optimizer identifies $M^{*,x}$ with it.

## Sources

- J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, "Martingale Benamou–Brenier: a probabilistic perspective", *The Annals of Probability* 48(5):2258–2289, 2020, <https://doi.org/10.1214/20-AOP1422>, read from arXiv:1708.04869v2, the copy that the second author links for this article on his publication page <https://www.mat.univie.ac.at/~mathias/>: Section 1.3, Theorem 1.11; Section 2, the construction in the proof of Theorem 2.2.
