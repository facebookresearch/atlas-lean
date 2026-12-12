# Completion time after first service

In an M/G/1 queue with $\sum_j\rho_j<1$, where $\rho_j=\lambda_j E[B_j]$, let the classes have independent Poisson arrivals of rates $\lambda_j>0$ and independent service requirements, independent of arrivals, with class-$j$ law $B_j$ of finite positive mean. The unit-rate server gives strict preemptive-resume priority to smaller class indices, first come first served within each class, without switching time or loss of service.

For a class-$i$ customer let $C_i$ be the elapsed time **from its first entry into service until departure**. It includes interruptions but not the wait before first service. Set $\rho_j=\lambda_j E[B_j]$ and $\sigma_{i-1}=\sum_{j<i}\rho_j$, with $\sigma_0=0$. The mean completion time satisfies

$$
E[C_i]=E[B_i]+\sigma_{i-1}E[C_i],\qquad
E[C_i]=\frac{E[B_i]}{1-\sigma_{i-1}}.
$$

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Poisson arrivals during an independent service time](../poisson-arrivals-during-an-independent-service-time.md)
- [Fresh start of the marked Poisson input after a stopping time](fresh-start-of-the-marked-poisson-input.md), which makes the higher-priority work arriving during a service an independent copy of the input.
- [Wald's equation](../../../martingales/wald-s-equations/wald-s-equation/wald-equation.md), for the mean of the service requirements arriving during an independent interval, which turns that fresh start into the successive portions of mean $\sigma_{i-1}E[C_i]$.
- The queue is taken to start from a deterministic state, the empty one, so that the input filtration carries the whole history; otherwise enlarge it by an independent initial state.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, §9.2, p. 92 (generalized service time immediately before eq. (9.5)), applying the successive portions of higher-priority work in §9.1, pp. 90–91, eq. (9.2).
- R. L. Schilling, [*An Introduction to Lévy and Feller Processes*](https://arxiv.org/pdf/1603.00251v2), 2016 course notes, Theorems 3.4 and 4.12 (a compound Poisson process is a Lévy process; its increments after a stopping time are fresh). Here the joint input records each class's count and its cumulative arriving service requirement.
