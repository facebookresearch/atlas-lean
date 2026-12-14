# Mean waiting and sojourn times by priority class

In a stationary M/G/1 queue let classes $1,\ldots,r$ have independent Poisson arrival streams of rates $\lambda_j>0$. Service requirements are independent of each other and of arrivals; within class $j$ they have law $B_j$ with positive mean and finite second moment. Put $\rho_j=\lambda_j E[B_j]$, $\sigma_0=0$ and $\sigma_k=\sum_{j=1}^k\rho_j$, and assume $\sigma_r<1$. The unit-rate server always serves the highest-priority class present (class $1$ is highest), first come first served within a class. Service interrupted by a higher class resumes without loss of work or switching time.

For a class-$i$ customer, $W_i$ is the time from arrival to **first service**, and $S_i$ the time from arrival to **departure**. For $1\le i\le r$ their means are

$$
E[W_i]=\frac{\tfrac12\sum_{j=1}^i\lambda_j E[B_j^2]}
{(1-\sigma_i)(1-\sigma_{i-1})},\qquad
E[S_i]=E[W_i]+\frac{E[B_i]}{1-\sigma_{i-1}}.
$$

## Remarks

Adan and Resing's argument (§9.2, p. 92), paraphrased: To see why the numerator stops at $i$, discard the lower classes. All work present just before the tagged arrival must finish before its first service, as must the higher-priority work that arrives while it waits. The initial workload is unchanged by switching the cutoff queue to non-preemptive priorities. The same higher-priority arrivals then prolong the wait in either queue, so Cobham's waiting-time formula applies with only classes $1,\ldots,i$. After first service, a fresh interval begins: the additional time is the tagged service extended by its interruptions, not another copy of the initial wait.

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Why lower-priority customers are invisible](lower-priority-invisibility.md)
- [The workload does not depend on the service order](../the-workload-does-not-depend-on-the-service-order.md)
- [Cobham's formula for non-preemptive priorities](../cobham-s-formula-for-non-preemptive-priorities.md)
- [Residual service in the priority cutoff queue](cutoff-residual-service.md)
- [Completion time after first service](mean-completion-time-after-first-service.md)

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, §9.2, p. 92: the waiting-time display following the comparison with §9.1, eq. (9.3), and the sojourn-time formula (9.5). For the second-moment form of the numerator see §§7.6–7.7, pp. 70–71, eq. (7.15).
