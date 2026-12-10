# Reducing martingale optimal transport to irreducible components

Let $\mu \preceq_C \nu$ be probability measures with finite first moment, with the decomposition into irreducible components $(\mu_k, \nu_k)$ and diagonal part $\eta$, and let $c$ satisfy the sufficient integrability condition with $C_M(\mu, \nu) < \infty$. A martingale plan $\pi = \sum_k \pi_k + \pi_F$ from $\mu$ to $\nu$ of finite cost is optimal if and only if every $\pi_k$ is optimal for the problem from $\mu_k$ to $\nu_k$.

## Depends on

- [Decomposition into irreducible components](decomposition-into-irreducible-components.md)

## Proof depends on

- [Decomposition into irreducible components](decomposition-into-irreducible-components.md)

## Proof

By the decomposition theorem, the martingale plans from $\mu$ to $\nu$ are exactly the sums $\sum_k \pi'_k + \pi_F$ with $\pi'_k$ an arbitrary martingale plan from $\mu_k$ to $\nu_k$ and the fixed diagonal part $\pi_F$. With $c(x, y) \ge a(x) + b(y)$ for $a \in L^1(\mu)$, $b \in L^1(\nu)$, each $\int c\,d\pi'_k$ and $\int c\,d\pi_F$ is $> -\infty$, and

$$\int c\,d(\sum_k \pi'_k + \pi_F) = \sum_k \int c\,d\pi'_k + \int c\,d\pi_F.$$

If the total is finite, so is each term, and the total is minimal exactly when each $\int c\,d\pi'_k$ is minimal.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix A.1, Corollary A.7.
