# Pollaczek–Khinchine mean waiting time

In a first-come, first-served M/G/1 queue, suppose the Poisson arrival rate is $\lambda>0$ and the i.i.d. nonnegative service times have the law of $B$, independent of the arrival process. If $E[B^2]<\infty$ and $\rho=\lambda E[B]<1$, the stationary waiting time $W$ of a typical arrival, **excluding its own service**, satisfies

$$
E[W]=\frac{\lambda E[B^2]}{2(1-\rho)}.
$$

## Proof

If $E[B]=0$, all services have length zero almost surely and there is no wait. Otherwise let $H$ be the event that an arrival finds the server busy, and $R$ the remaining service time on that event. Applied to the server alone, Little's law gives the busy fraction $\lambda E[B]=\rho$, so PASTA gives $\Pr(H)=\rho$. It also identifies the distribution of the number already waiting with that of the stationary waiting-line length $L_q$, which excludes the customer in service.

The arrival waits for the unfinished service, if any, and then for each customer already in line. Their service requirements still have mean $E[B]$: whether they are waiting does not depend on the lengths of their own services. Thus

$$
E[W]=\rho E[R\mid H]+E[L_q]E[B].
$$

Little's law for the waiting line gives $E[L_q]=\lambda E[W]$. The stationary wait has finite mean by the second-moment bound, independently of the formula being proved. We may therefore subtract $\rho E[W]$ to obtain $(1-\rho)E[W]=\rho E[R\mid H]$. Substituting $E[R\mid H]=E[B^2]/(2E[B])$ gives the result.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Stationary waiting and queue-length averages in the M/G/1 queue](stationary-waiting-and-queue-length-averages.md)
- [Poisson arrivals see time averages](../poisson-arrivals-see-time-averages.md)
- [Residual service law conditional on a busy arrival](residual-service-law-at-a-busy-arrival.md)
- [Little's law](../littles-law/littles-law.md)

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), Eindhoven University of Technology (2015), §§7.6–7.7, pp. 70–71, (7.14)–(7.15): mean-value balance and the conditional residual service time.
- R. G. Gallager, [*Discrete Stochastic Processes*, Chapter 4](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/931ffa0940899c27f34b71ad64fd2bb0_MIT6_262S11_chap04.pdf), MIT 6.262 (2011), §§4.5.4–4.5.5, pp. 186–187, (4.44)–(4.50): the busy fraction, the service requirements of waiting customers, and the mean delay for a general service law.
