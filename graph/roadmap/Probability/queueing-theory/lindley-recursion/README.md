# Lindley recursion

- [Lindley workload started from zero](empty-start-lindley-workload.md)
- [Running and all-time maxima of a walk](running-and-all-time-walk-maxima.md)
- [Forward and reversed walk maxima have the same law](forward-and-reversed-walk-maxima-have-the-same-law.md)
- [Finiteness of the walk supremum for service-minus-interarrival increments](finiteness-criterion-for-the-all-time-walk-maximum.md)
- [Reversal identifies the finite-horizon workload law](finite-horizon-lindley-reversal-law.md)
- [Stationary workload for stationary ergodic increments](loynes-stationary-workload-for-ergodic-increments.md)
- [The supremum of the random walk is a stationary law of Lindley's recursion](stationary-law-of-the-lindley-recursion.md)
- [Regeneration at empty-system arrivals in the M/G/1 queue](mg1-empty-arrival-regeneration.md)
- [Cycle occupation and the calendar-time stationary law of the M/G/1 queue](mg1-cycle-occupation-stationary-law.md)
- [Stationary waiting and queue-length averages in the M/G/1 queue](mg1-stationary-average-limits.md)
- [Residual service law conditional on a busy arrival](residual-service-law-at-a-busy-arrival.md)
- [Pollaczek–Khinchine mean waiting time](pollaczek-khinchine-mean-value-formula.md)
- [Kingman's bound for the GI/G/1 queue](kingman-s-bound-for-the-gi-g-1-queue.md)
- [Stationary ergodic sequences and their shifts](stationary-ergodic-sequences-and-their-shifts.md) — define stationarity and ergodicity through the law on sequence space.
- [Time reversal preserves stationarity and ergodicity](time-reversal-preserves-stationary-ergodicity.md) — justify applying the ergodic theorem to backward increments.
- [Eventual agreement of two processes](eventual-agreement-of-two-processes.md) — specify the almost-sure cutoff in stationary coupling.
- [Total variation bound from eventual agreement](total-variation-bound-from-eventual-agreement.md) — bound the distance between laws by the tail of the agreement cutoff.

## M/G/1 cycles and averages

The M/G/1 pages separate the customer clock from calendar time. Arrivals to an empty system delimit whole regenerative cycles, including their idle part. The cycle-occupation page identifies normalized occupation with the calendar-time stationary law; the averages page states both the customer waiting-time average and the time average of the number waiting. The stationary workload, finite-mean waiting bound, ergodic theorem and Little's law are separate prerequisites.

## M/G/1 average arguments

For these averages assume a work-conserving FCFS queue with Poisson rate $\lambda>0$ and i.i.d. nonnegative services $B$ independent of arrivals, $\rho=\lambda E[B]<1$ and $E[B^2]<\infty$. An interarrival time $A$ is exponential with mean $1/\lambda$. The increments of Lindley's recursion have mean $E[B]-1/\lambda<0$, so the stationary customer waiting sequence exists and is ergodic. Almost-sure finiteness is not enough for the first limit: Kingman's bound gives a finite *mean* because $A$ and $B$ both have finite second moments. The ergodic theorem then gives the customer average.

For the time average, successive arrivals to an empty system begin independent, identically distributed cycles of finite mean length because $\rho<1$. The area under the waiting-line length during a cycle is the sum of the waits of its customers. The regenerative occupation formula identifies the time average with the stationary mean; the waiting-line version of Little's law gives $E[L_q]=\lambda E[W]$, which is finite. The [regeneration page](mg1-empty-arrival-regeneration.md) states the i.i.d. cycle structure; the [occupation page](mg1-cycle-occupation-stationary-law.md) includes finite mean cycle length and the calendar-time law.

## Sources for the M/G/1 averages

- L. Györfi and G. Morvai, [“Queueing for ergodic arrivals and services”](https://math.bme.hu/~morvai/publications/papers/GyorfiMorvai2002ARX.pdf), *Limit Theorems in Probability and Statistics*, vol. II (2002), pp. 127–141, §2.1, Theorem 1, and §2.3, Corollary 2 (stationary ergodic waiting times for negative mean increments).
- Y. Chen and W. Whitt, [“Algorithms for the upper bound mean waiting time in the GI/GI/1 queue”](https://www.columbia.edu/~ww2040/Chen-Whitt2020Algorithms.pdf), *Queueing Systems* (2020), §2.2, (2.5)–(2.6) (Kingman's finite second-moment bound, in units of mean interarrival time).
- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), Eindhoven University of Technology (2015), Chapter 7, (7.1) and §7.1 (load and equilibrium), §7.9, (7.18) (mean busy period in the density model), and Chapter 7 introduction, (7.1), p. 61 (the model).
- M. Vlasiou, [“Regenerative Processes”](https://arxiv.org/pdf/1404.5603v1), fixed version arXiv:1404.5603v1, Remark 1, Theorem 1(a), (1), and Example 2, pp. 2–4 (stationary construction, cycle occupation and finite-mean cycles of the subcritical GI/GI/1 queue). The survey presents these as established results, with references to published books; Sigman's fixed 2009 notes also give the occupation and stationary-version results.
- R. G. Gallager, [*Discrete Stochastic Processes*, Chapter 4](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/931ffa0940899c27f34b71ad64fd2bb0_MIT6_262S11_chap04.pdf), MIT 6.262 (2011), §§4.5.3–4.5.5, Example 4.5.3, Theorem 4.5.3 and (4.44)–(4.50), pp. 180–187 (regeneration, customer waits and time-average queue length).
- K. Sigman, [*Regenerative Processes*](https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-RP.pdf), 2009, §§2.1, 2.3–2.5, Theorems 2.1, 2.3 and 2.5 and Corollary 2.1, pp. 2–10 (cycle occupation, delayed cycles and stationary versions).
- [Square integrability of stationary waiting for bounded queue inputs](square-integrability-for-bounded-queue-inputs.md) — Bounded inputs and negative drift justify squaring the stationary recursion.
- [The stationary idle-time identity for bounded queue inputs](stationary-idle-time-identity-for-bounded-queue-inputs.md) — Expresses stationary mean waiting in terms of the next unused interarrival time.
