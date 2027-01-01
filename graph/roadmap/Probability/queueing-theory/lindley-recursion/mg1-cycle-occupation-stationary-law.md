# Cycle occupation and the calendar-time stationary law of the M/G/1 queue

Consider a work-conserving, first-come, first-served M/G/1 queue with Poisson arrival rate $\lambda>0$ and independent, identically distributed nonnegative service times with the law of $B$, independent of the arrivals, with $\lambda E[B]<1$. Start with an arrival to an empty system at time zero. Let $C$ be the time of the next arrival that finds the system empty, and let $L_q(t)$ be the number waiting at time $t$, excluding the customer in service. The whole empty-arrival cycle has $0<E[C]<\infty$.

There is a stationary version of the queue. If $L_q^*$ is its number waiting at a fixed calendar time, then, for every $k\in\{0,1,2,\ldots\}$,

$$
\pi_k:=\Pr(L_q^*=k)
=\frac{E\!\left[\int_0^C\mathbf 1_{\{L_q(t)=k\}}\,dt\right]}{E[C]},
\qquad \sum_{k=0}^{\infty}\pi_k=1.
$$

For each such $k$, almost surely,

$$
\lim_{T\to\infty}\frac1T\int_0^T\mathbf 1_{\{L_q(t)=k\}}\,dt=\pi_k.
$$

More generally, for a function $f:\{0,1,2,\ldots\}\to\mathbb R$ such that

$$
E\!\left[\int_0^C|f(L_q(t))|\,dt\right]<\infty,
$$

almost surely,

$$
\lim_{T\to\infty}\frac1T\int_0^T f(L_q(t))\,dt
=\frac{E\!\left[\int_0^C f(L_q(t))\,dt\right]}{E[C]}
=E[f(L_q^*)].
$$

The probabilities $\pi_k$ concern the calendar-time stationary law, not the state at an empty-system arrival. The queue begun empty at time zero is not asserted to be stationary. No convergence of $\Pr(L_q(t)=k)$ at a fixed time $t$ is asserted here.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Regeneration at empty-system arrivals in the M/G/1 queue](mg1-empty-arrival-regeneration.md)
- [Mean busy period of the M/G/1 queue](../mg1-queue/expected-duration-of-an-mg1-busy-period.md), for the busy part when mean service is positive; the fixed survey below gives finite mean whole cycles for general service laws.
- [Renewal-reward theorem](../../point-processes/renewal-processes/renewal-reward-theorem.md)

## Sources

- M. Vlasiou, [“Regenerative Processes”](https://arxiv.org/pdf/1404.5603v1), fixed version arXiv:1404.5603v1, Example 2, p. 4: finite mean empty-arrival cycles for a subcritical single-server queue with general service laws; Theorem 1(a), (1), p. 3, for cycle occupation.
- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), 26 March 2015, Chapter 7 introduction, (7.1), p. 61, and §7.9, (7.18), p. 73: the model and mean busy period in the density case.
- K. Sigman, [*Regenerative Processes*](https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-RP.pdf), 2009, §2.1, Theorem 2.1 and Corollary 2.1, pp. 2–4 (cycle occupation and time averages); §2.4, pp. 7–8 (stationary versions); §2.5, Theorem 2.5, pp. 8–10 (time averages as stationary expectations). These results apply to the empty-arrival regenerative queue.
- R. G. Gallager, [*Discrete Stochastic Processes*, Chapter 4](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/931ffa0940899c27f34b71ad64fd2bb0_MIT6_262S11_chap04.pdf), MIT 6.262 (2011), §4.5.3, Example 4.5.3, pp. 180–183 (the queue cycles), and §4.4, Theorem 4.4.1 and Corollary 4.4.1, pp. 171–173 (integrable cycle rewards and the extension to i.i.d. rewards depending on the whole cycle).
