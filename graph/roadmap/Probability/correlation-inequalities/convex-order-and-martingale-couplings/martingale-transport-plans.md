# Martingale transport plans

For $\mu, \nu \in \mathcal P_1(\mathbb R)$, a *martingale transport plan* (martingale coupling) from $\mu$ to $\nu$ is a [coupling](../../../MeasureTheory/optimal-transport/monge-kantorovich-existence-theorem/couplings.md) $\pi$ of $\mu$ and $\nu$ that has a [regular conditional distribution](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md) $(\pi_x)_{x \in \mathbb R}$ of the second coordinate given the first with $\int |y|\,d\pi_x(y) < \infty$ and $\int y\,d\pi_x(y) = x$ for $\mu$-almost every $x$. Their set is $\Pi_M(\mu, \nu)$.

## Sources

- M. Beiglböck, M. Nutz and N. Touzi, *Complete Duality for Martingale Optimal Transport on the Line*, [§1, p. 2, after (1.1)](https://arxiv.org/pdf/1507.00671v3#page=2), define the two-marginal class by conditional expectation and give the equivalent barycenter condition for the disintegration with respect to the first marginal.
- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 1.1 (the definition of $\Pi_M(\mu, \nu)$ through the disintegration $(\pi_x)$ with respect to the first marginal).
  The definition is before (2).
