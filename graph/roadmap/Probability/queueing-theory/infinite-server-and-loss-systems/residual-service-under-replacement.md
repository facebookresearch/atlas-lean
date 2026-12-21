# Residual service under immediate replacement

Let $B$ be a strictly positive service time with finite mean $m$. Write $R$ for its equilibrium residual law, with density $r\mapsto \Pr(B>r)/m$ on $[0,\infty)$. Fix an integer $n\ge 0$ and keep $n$ servers continuously busy. At each server the remaining service decreases at unit speed. At zero, start a new service immediately. All new service times are independent copies of $B$, independent of the initial residuals.

If the $n$ initial residuals are independent with law $R$, then at each fixed time $t\ge 0$ the $n$ residuals, one per server, are again independent with law $R$. At a completion time use the new service time as the residual. For $n=0$ the state stays empty.

## Depends on

- [Equilibrium residual measure](../equilibrium-residual-service-measures/equilibrium-residual-measure.md)
- [Arrival times from interarrival times](../../point-processes/poisson-processes/arrival-time.md): at each server the first gap is its initial residual and the subsequent gaps are full service times.

## Proof depends on

- [Mass of the equilibrium residual measure](../equilibrium-residual-service-measures/equilibrium-residual-measure-univ.md)
- [Divergence of renewal epochs](../../point-processes/renewal-processes/ae-tendsto-arrival-time.md)
- [Renewal function of the equilibrium renewal process](../../point-processes/renewal-processes/lintegral-count-of-has-law-equilibrium-r.md): the expected count of completions at one server.

## Sources

- S. Zachary, [*A note on insensitivity in stochastic networks*](https://arxiv.org/pdf/math/0611526v1), §2, p. 3 (residual law and independent renewal processes) and proof of Theorem 1, p. 4 (the fixed population with replacement). The [arXiv listing](https://arxiv.org/abs/math/0611526v1) of 17 November 2006, read 21 December 2026, records acceptance for *Journal of Applied Probability* 44(1), March 2007.
