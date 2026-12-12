# Mean work balance for a tagged priority arrival

Consider a single-server M/G/1 queue with $r$ classes of customers. Class $j$ arrives in an independent Poisson stream of rate $\lambda_j > 0$, and its service requirements are i.i.d. copies of a nonnegative random variable $B_j$ with $0 < E[B_j]$ and finite second moment $E[B_j^2] < \infty$; the service requirements are independent of one another and of the arrival streams. Put $\rho_j = \lambda_j E[B_j]$, $\sigma_0 = 0$ and $\sigma_i = \rho_1 + \dots + \rho_i$, and assume $\sigma_r < 1$. The server is work-conserving, never interrupts a service in progress, and on each completion takes the first waiting customer of the highest class present (class $1$ is highest), first come first served within a class.

Assume the queue is in a stationary regime in which, for every class $j$, the mean number waiting $E[L^q_j]$ and the mean waiting time $E[W_j]$ are finite. Write

$$
R_* = \tfrac12 \sum_{j=1}^{r} \lambda_j E[B_j^2] = \sum_{j=1}^{r} \rho_j E[R_j], \qquad E[R_j] = \frac{E[B_j^2]}{2 E[B_j]},
$$

for the stationary mean remaining service at the server (taken as $0$ when the server is idle); each term is finite because $E[B_j^2] < \infty$. Fix a class $i$ with $1 \le i \le r$. Let $Y_i$ be the work already ahead of a stationary class-$i$ arrival at its moment of arrival: the remaining service of the customer in service, if any, plus the full service requirements of all customers of classes $1, \dots, i$ already waiting. Then

$$
E[Y_i] = R_* + \sum_{j=1}^{i} E[B_j]\, E[L^q_j], \qquad E[W_i] = \frac{E[Y_i]}{1 - \sigma_{i-1}}.
$$

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Poisson arrivals see time averages](../poisson-arrivals-see-time-averages.md): a stationary arrival finds a class-$j$ customer in service with probability $\rho_j$ and then a mean residual service $E[R_j]$, and the stationary arrival averages of the waiting counts equal their time averages.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, §9.1, pp. 89–91. For class $1$, the work balance $E[W_1] = E[L^q_1] E[B_1] + \sum_{j=1}^{r} \rho_j E[R_j]$ (the display on p. 89). For $i > 1$, the decomposition of the waiting time into the initial work $X_1$ with mean $\sum_{j=1}^{i} E[L^q_j] E[B_j] + \sum_{j=1}^{r} \rho_j E[R_j]$ and the higher-priority work arriving during the wait, giving $E[W_i] = E[X_1]/(1 - \sigma_{i-1})$, equation (9.2).
