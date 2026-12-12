# Stationary waiting and queue-length averages in the M/G/1 queue

Consider a work-conserving, first-come, first-served M/G/1 queue. Arrivals are Poisson of rate $\lambda>0$, and service times are i.i.d. nonnegative random variables with the law of $B$, independent of the arrival process. If $\rho=\lambda E[B]<1$ and $E[B^2]<\infty$, the queue has a stationary regime with finite mean waiting time before service. Write $W$ for the wait of a typical arrival in that regime and $L_q$ for the number waiting, excluding the customer in service, at a stationary time.

The two averages use different clocks. For the waits $W_j$ of successive customers and the number $L_q(t)$ waiting at time $t$, almost surely

$$
\lim_{n\to\infty}\frac1n\sum_{j=1}^n W_j=E[W]<\infty,\qquad
\lim_{T\to\infty}\frac1T\int_0^T L_q(t)\,dt=E[L_q]<\infty.
$$

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Stationary workload for stationary ergodic increments](loynes-stationary-workload-for-ergodic-increments.md)
- [Kingman's bound for the GI/G/1 queue](kingman-s-bound-for-the-gi-g-1-queue.md)
- [Birkhoff pointwise ergodic theorem](../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [Cycle occupation and the calendar-time stationary law of the M/G/1 queue](mg1-cycle-occupation-stationary-law.md)
- [Little's law](../littles-law/littles-law.md)

## Sources

- L. Györfi and G. Morvai, [“Queueing for ergodic arrivals and services”](https://math.bme.hu/~morvai/publications/papers/GyorfiMorvai2002ARX.pdf), *Limit Theorems in Probability and Statistics*, vol. II (2002), pp. 127–141, §2.1, Theorem 1, and §2.3, Corollary 2 (stationary ergodic waiting times for negative mean increments).
- Y. Chen and W. Whitt, [“Algorithms for the upper bound mean waiting time in the GI/GI/1 queue”](https://www.columbia.edu/~ww2040/Chen-Whitt2020Algorithms.pdf), *Queueing Systems* (2020), §2.1, (2.2), and §2.2, (2.5)–(2.6) (finite mean waits and Kingman's second-moment bound).
- K. Sigman, [*Regenerative Processes*](https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-RP.pdf), 2009, §2.3, Theorem 2.3, pp. 5–7 (delayed cycles), §2.4, pp. 7–8 (stationary versions), and §2.5, Theorem 2.5, pp. 8–10 (calendar-time averages as stationary expectations).
- R. G. Gallager, [*Discrete Stochastic Processes*, Chapter 4](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/931ffa0940899c27f34b71ad64fd2bb0_MIT6_262S11_chap04.pdf), MIT 6.262 (2011), §§4.5.3–4.5.5, Example 4.5.3, Theorem 4.5.3 and (4.44)–(4.50), pp. 180–187 (regeneration, customer waits and time-average queue length).
