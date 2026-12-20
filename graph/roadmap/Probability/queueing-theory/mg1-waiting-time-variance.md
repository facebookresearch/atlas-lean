# Variance of the waiting time in the M/G/1 queue

Consider a single FCFS server with
Poisson arrivals of rate $\lambda>0$ and independent identically distributed nonnegative
service times $B$ of positive mean and finite third moment. Write $\rho=\lambda E[B]<1$.
Let $W$ have a stationary arrival-epoch waiting law, excluding the customer’s own service:
for independent $W,B,A$ with $A$ exponential of rate $\lambda$, the law of $\max(0,W+B-A)$
is again the law of $W$.
Let $R$ have the residual service law at a busy arrival, with density $P(B>t)/E[B]$ on
$t\ge0$. The unconditional wait $W$ and the residual service time $R$ have finite second moments.
The residual moments are $E[R]=E[B^2]/(2E[B])$ and $E[R^2]=E[B^3]/(3E[B])$. The wait satisfies
$E[W]=\rho E[R]/(1-\rho)$ and $E[W^2]=2E[W]^2+\rho E[R^2]/(1-\rho)$.
Its variance is $\rho(\rho E[R]^2+(1-\rho)E[R^2])/(1-\rho)^2$.

## Sources

- I. Adan and J. Resing, *Queueing Systems* (26 March 2015), [§7.5, (7.10)–(7.13), pp. 68–69](https://www.win.tue.nl/~iadan/queueing.pdf#page=68), for the recursion, and [§§7.7–7.8, pp. 71–72](https://www.win.tue.nl/~iadan/queueing.pdf#page=71), for the residual moments and the variance following (7.17). The notes calculate using densities; here the service law may have atoms and the wait’s second moment is proved finite.
