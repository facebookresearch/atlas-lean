# Stationary regime of the non-preemptive priority queue

Consider a unit-rate single server with unlimited waiting space and $r\ge 1$ active classes. The server is work-conserving and uses non-preemptive priorities, class $1$ highest, with first-come first-served order within each class. The classes have independent Poisson arrival streams of rates $\lambda_j>0$ and independent nonnegative service requirements of laws $B_j$, with $0<E[B_j]<\infty$; the service requirements are independent of the arrival streams conditional on the classes. Suppose that the total load $\rho=\sum_j\lambda_j E[B_j]$ is below $1$. The state $Q(t)$ records an idle symbol or the in-service customer's class and remaining service, together with the finite list of waiting customers' classes and service requirements in arrival order. Use the Borel sets of the countable disjoint union of these finite products of class labels and nonnegative reals. The state is observed after events at time $t$, with right-continuous paths and left limits. Rate-zero classes can be left out.

Then this queue has a stationary version $Q^*$. For each $s\ge 0$, the process $(Q^*(s+t))_{t\ge 0}$ has the same law as $(Q^*(t))_{t\ge 0}$, not just the same law at one time. Its one-time law is the normalized occupation measure of an ordinary empty-to-empty cycle: for any measurable set $A$ of queue states,

$$
P(Q^*(0)\in A)=\frac{E\!\left[\int_0^C \mathbf{1}_{\{Q(t)\in A\}}\,dt\right]}{E[C]},
$$

where the ordinary cycle starts empty and has length $C$. In the stationary construction the initial cycle is sampled with length bias, and the observation starts at a uniform position within it; the cycles after this initial remainder are independent ordinary cycles. The result concerns the entire queue state, not just its workload. It does not assert finite class mean waiting times from positive recurrence alone.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md): the class arrival model.

## Proof depends on

- [Finite-mean cycles of a non-preemptive priority queue](finite-mean-cycles-of-non-preemptive-priorities.md): the ordinary empty-to-empty cycle has positive finite mean under $\rho<1$.
- [A stationary version of a regenerative process](../../point-processes/renewal-processes/stationary-version-of-a-regenerative-process.md): for i.i.d. path cycles of positive finite mean, construct the stationary delayed version.

## Expansion

Establish regeneration of the **full labelled priority-queue path** at empty returns: the next cycle, including which classes arrive and the service requirements and order of customers, has the ordinary empty-start cycle law and is independent of the completed cycles. This requires fresh marked input at the empty-return times and the reset of the queue state. Equality of the workload and busy intervals with an FCFS reference queue does not give independence of these priority-queue paths.

## Sources

- K. Sigman, [*Regenerative Processes*](https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-RP.pdf), Columbia University, 2009, §2.4, equations (10)–(11) (stationary delay cycle and shift invariance), and §2.5, Theorem 2.5 (stationary occupation averages).
- I. Adan and J. Resing, [*Queueing Systems*](https://www.win.tue.nl/~iadan/queueing.pdf), 26 March 2015, §§7.9, 9.1 and 9.4 (the busy-period mean, the non-preemptive discipline, and the service-order comparison behind the cycle mean).
