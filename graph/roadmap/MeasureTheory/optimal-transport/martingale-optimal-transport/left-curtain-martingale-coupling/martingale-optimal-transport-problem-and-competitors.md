# The martingale optimal transport problem and competitors

Let $\mu, \nu$ be probability measures on $\mathbb R$ with finite first moment and let $c : \mathbb R \times \mathbb R \to \mathbb R$ be Borel measurable with $c(x, y) \ge a(x) + b(y)$ for some $a \in L^1(\mu)$ and $b \in L^1(\nu)$ (the *sufficient integrability condition*), so that $\int c\,d\pi \in (-\infty, \infty]$ is defined for every coupling $\pi$ of $\mu$ and $\nu$.

- The *martingale optimal transport problem* is to minimize $\int c\,d\pi$ over the [martingale transport plans](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/martingale-transport-plans.md) $\pi \in \Pi_M(\mu, \nu)$; its value is $C_M(\mu, \nu) = \inf_{\pi \in \Pi_M(\mu, \nu)} \int c\,d\pi$, and a plan attaining it is *optimal*.
- For a measure $\alpha$ on $\mathbb R \times \mathbb R$ with finite first moment in the second variable, a measure $\alpha'$ on the same space is a *competitor* of $\alpha$ if it has the same marginals and, for disintegrations $(\alpha_x)$ and $(\alpha'_x)$ with respect to the first marginal, $\int y\,d\alpha_x(y) = \int y\,d\alpha'_x(y)$ for almost every $x$.

## Depends on

- [Martingale transport plans](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/martingale-transport-plans.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 1.1 (the sufficient integrability condition and problem (2)) and Definition 1.10.
