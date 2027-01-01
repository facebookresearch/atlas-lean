# Finite-mean cycles of a non-preemptive priority queue

Consider a unit-rate single server with unlimited waiting space and $r\ge 1$ active classes. For each class $j$, arrivals form a Poisson process of rate $\lambda_j>0$, independently across classes. Service requirements of that class are independent copies of a nonnegative random variable $B_j$ with $0<E[B_j]<\infty$, independent across customers and of the arrival processes. The server is work-conserving, never interrupts a service, and selects a waiting customer from the highest priority class present, first come first served within that class. Class $1$ has highest priority. Write $\lambda=\sum_j\lambda_j$ and $\rho=\sum_j\lambda_j E[B_j]<1$. A rate-zero class can be omitted; the assertion concerns queues with active arrivals.

Start from empty. A cycle waits for the next arrival and ends when the system is next empty after admitting that arrival. Observe the state after processing simultaneous events, including any zero-duration services at that time. If the first arrival's service is zero, the busy portion of the cycle is zero. The mean length of a cycle started from empty is

$$
E[C]=\frac{1}{\lambda}+\frac{E[B]}{1-\rho}=\frac{1}{\lambda(1-\rho)},\qquad
\mathcal L(B)=\sum_{j=1}^{r}\frac{\lambda_j}{\lambda}\mathcal L(B_j).
$$

Here $B$ is the service requirement at a pooled arrival. No service second moment is needed for this cycle-length assertion.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md): the independent class arrival streams.

## Proof depends on

- [Superposition](../../point-processes/poisson-processes/add.md): the pooled arrival rate is the sum of the class rates.
- [Thinning](../../point-processes/poisson-processes/thinning-2.md): retaining one class of independently marked arrivals gives that class's Poisson stream.
- [Class marks in a Poisson superposition](class-marks-in-a-poisson-superposition.md): the pooled service law is an independent mixture of the class service laws.
- [Exponential interarrival times of a Poisson process](../../point-processes/poisson-processes/has-law-interarrival.md): the idle wait from the empty initial state has mean $1/\lambda$.
- [The workload does not depend on the service order](../mg1-queue/the-workload-does-not-depend-on-the-service-order.md): couplings of work-conserving schedules do not change the workload.
- [Busy Set eq of same inputs](../mg1-queue/busy-set-eq-of-same-inputs.md): the reference queue has the same busy intervals on those inputs.
- [Mean busy period of the M/G/1 queue](../mg1-queue/expected-duration-of-an-mg1-busy-period.md): the mean of the reference busy portion.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://www.win.tue.nl/~iadan/queueing.pdf), 26 March 2015, p. 19 (Poisson merging and splitting), §4.6 (idle and busy portions), §7.9 equation (7.18) (busy-period mean), §9.1 (discipline), and §9.4 p. 94 (workload independence).
