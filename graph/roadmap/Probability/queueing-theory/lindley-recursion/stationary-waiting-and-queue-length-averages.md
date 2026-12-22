# Stationary waiting and queue-length averages in the M/G/1 queue

Consider a work-conserving, first-come, first-served M/G/1 queue. Arrivals are Poisson of rate $\lambda>0$, and service times are i.i.d. nonnegative random variables with the law of $B$, independent of the arrival process. If $\rho=\lambda E[B]<1$ and $E[B^2]<\infty$, the queue has a stationary regime with finite mean waiting time before service. Write $W$ for the wait of a typical arrival in that regime and $L_q$ for the number waiting, excluding the customer in service, at a stationary time.

The two averages use different clocks. For the waits $W_j$ of successive customers and the number $L_q(t)$ waiting at time $t$, almost surely

$$
\lim_{n\to\infty}\frac1n\sum_{j=1}^n W_j=E[W]<\infty,\qquad
\lim_{T\to\infty}\frac1T\int_0^T L_q(t)\,dt=E[L_q]<\infty.
$$

## Proof

An interarrival time $A$ is exponential with mean $1/\lambda$. The increments of Lindley's recursion have mean $E[B]-1/\lambda<0$, so the stationary customer waiting sequence exists and is ergodic. Almost-sure finiteness is not enough for the first limit: Kingman's bound gives a finite *mean* because $A$ and $B$ both have finite second moments. The ergodic theorem then gives the customer average.

For the time average, successive arrivals to an empty system begin independent, identically distributed cycles of finite mean length because $\rho<1$. The area under the waiting-line length during a cycle is the sum of the waits of its customers. The regenerative occupation formula identifies the time average with the stationary mean; the waiting-line version of Little's law gives $E[L_q]=\lambda E[W]$, which is finite.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Stationary workload for stationary ergodic increments](loynes-stationary-workload-for-ergodic-increments.md)
- [Kingman's bound for the GI/G/1 queue](kingman-s-bound-for-the-gi-g-1-queue.md)
- [Birkhoff pointwise ergodic theorem](../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [Renewal-reward theorem](../../point-processes/renewal-processes/renewal-reward-theorem.md)
- [Little's law](../littles-law/littles-law.md)

## Expansion

Link the regenerative occupation formula for the M/G/1 queue at successive arrivals to an empty system, including the finite mean cycle length and the identification of the normalized cycle occupation with the calendar-time stationary law.

## Sources

- L. Györfi and G. Morvai, [“Queueing for ergodic arrivals and services”](https://math.bme.hu/~morvai/publications/papers/GyorfiMorvai2002ARX.pdf), *Limit Theorems in Probability and Statistics*, vol. II (2002), pp. 127–141, §2.1, Theorem 1, and §2.3, Corollary 2 (stationary ergodic waiting times for negative mean increments).
- Y. Chen and W. Whitt, [“Algorithms for the upper bound mean waiting time in the GI/GI/1 queue”](https://www.columbia.edu/~ww2040/Chen-Whitt2020Algorithms.pdf), *Queueing Systems* (2020), §2.2, (2.5)–(2.6) (Kingman's finite second-moment bound, in units of mean interarrival time).
- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), Eindhoven University of Technology (2015), Chapter 7, (7.1) and §7.1 (load and equilibrium), §7.9, (7.18) (mean busy period).
- M. Vlasiou, [“Regenerative Processes”](https://arxiv.org/pdf/1404.5603v1), Remark 1, Theorem 1(a), (1), and Example 2, pp. 2–4 (stationary construction, cycle occupation and finite-mean cycles of the subcritical GI/GI/1 queue).
- R. G. Gallager, [*Discrete Stochastic Processes*, Chapter 4](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/931ffa0940899c27f34b71ad64fd2bb0_MIT6_262S11_chap04.pdf), MIT 6.262 (2011), §§4.5.3–4.5.5, Example 4.5.3, Theorem 4.5.3 and (4.44)–(4.50), pp. 180–187 (regeneration, customer waits and time-average queue length).
