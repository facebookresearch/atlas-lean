# Residual service in the priority cutoff queue

Fix $i$ and keep only classes $1,\ldots,i$ in a stationary, work-conserving **non-preemptive** M/G/1 priority queue. Class $1$ has highest priority, with first-come, first-served order within each class. The classes have independent Poisson arrivals of rates $\lambda_j>0$. Their service requirements are independent of one another and of arrivals, with class-$j$ law $B_j$, positive mean and finite second moment. Put $\rho_j=\lambda_j E[B_j]$ and assume $\sum_{j=1}^i\rho_j<1$.

Let $R_{\le i}$ be the remaining service requirement of the customer in service just before a class-$i$ arrival, or zero if the server is idle. If $R^{(j)}$ denotes the equilibrium residual time for a class-$j$ service, then

$$
E[R_{\le i}]=\sum_{j=1}^i\rho_j E[R^{(j)}]
=\frac12\sum_{j=1}^i\lambda_j E[B_j^2].
$$

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)
- [Equilibrium residual service time](../residual-service-time-seen-by-a-random-arrival.md)

## Proof depends on

- [Renewal-reward theorem](../../../point-processes/renewal-processes/renewal-reward-theorem.md)
- [Poisson arrivals see time averages](../../poisson-arrivals-see-time-averages.md)

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, §§3.4–3.5, pp. 26–27 (rate balance, server occupation and Poisson sampling); §§7.6–7.7, pp. 70–71, eq. (7.15) (conditional residual mean); §9.1, pp. 89–90 (class-weighted residual in the work seen at arrival); §9.2, p. 92 (cutoff at class $i$).
- K. Sigman, [*Some basic renewal theory: The Renewal Reward Theorem*](https://www.columbia.edu/~ks20/4106-18-Fall/Notes-RRT.pdf), 2018, Theorem 1.2 and §1.4, Proposition 1.1, pp. 6–7 (integrated remaining lifetime over one interval).
