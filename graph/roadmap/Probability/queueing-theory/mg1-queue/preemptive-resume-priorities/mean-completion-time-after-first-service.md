# Completion time after first service

In an M/G/1 queue with $\sum_j\rho_j<1$, where $\rho_j=\lambda_j E[B_j]$, let classes $j=1,\ldots,r$ have independent Poisson arrivals of rates $\lambda_j>0$ and independent service requirements, independent of arrivals, with class-$j$ law $B_j$ of finite positive mean. The unit-rate server gives strict preemptive-resume priority to smaller class indices, first come first served within each class, without switching time or loss of service. The content of the queue at time $0$ is independent of the arrivals and service requirements after time $0$, as it is when the queue starts empty or is stationary.

For a class-$i$ customer that arrives after time $0$, let $C_i$ be the elapsed time **from its first entry into service until departure**. It includes interruptions but not the wait before first service. Set $\sigma_{i-1}=\sum_{j<i}\rho_j$, with $\sigma_0=0$. The mean completion time satisfies

$$
E[C_i]=E[B_i]+\sigma_{i-1}E[C_i],\qquad
E[C_i]=\frac{E[B_i]}{1-\sigma_{i-1}}.
$$

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Poisson arrivals during an independent service time](../poisson-arrivals-during-an-independent-service-time.md)
- [Fresh marked Poisson input after a stopping time](fresh-marked-poisson-input-after-a-stopping-time.md)

## Expansion

Let $T$ be the customer's first-service time. From $T$ on, no customer of a class $j<i$ is present, and $C_i$ ends when the server has done $B_i$ plus all class-$j$ work, $j<i$, that arrives after $T$ and before the end. So $C_i$ is a stopping time of the input after $T$, not a time independent of it, and the linked page on arrivals during an independent service time does not cover the count. A good expansion adds and links pages for these steps:

- **Wald's identity for compound Poisson work at a stopping time.** For the class-$j$ work $V_j(t)$ arrived by time $t$ and a stopping time $\tau$ of the input's filtration with $E[\tau]<\infty$, $E[V_j(\tau)]=\lambda_j E[B_j]E[\tau]$. Related pages exist in discrete time, [Wald's equation](../../../martingales/wald-s-equations/wald-s-equation/wald-equation.md) and [Optional stopping for submartingales at a bounded stopping time](../../../martingales/optional-stopping-theorem/bounded-optional-stopping.md), and for the Poisson count, [Compensated Poisson martingale](../../../point-processes/poisson-processes/poisson-martingales/compensated-poisson-martingale.md).
- **Finiteness of $E[C_i]$.** The first equation does not determine $E[C_i]$ when $E[C_i]=\infty$. Applying the identity at the bounded stopping time $C_i\wedge n$ gives $E[C_i\wedge n]\le E[B_i]+\sigma_{i-1}E[C_i\wedge n]$, so $E[C_i\wedge n]\le E[B_i]/(1-\sigma_{i-1})$, and monotone convergence gives $E[C_i]<\infty$.
- **The initial content.** $T$ depends on the content at time $0$, so it is a stopping time of $\sigma(X_0)\vee\mathcal F_t$, where $X_0$ is that content and $\mathcal F_t$ the natural filtration of the input, and in general not of $\mathcal F_t$ alone. Conditioning on $X_0$, which is independent of the input, reduces to a deterministic start, where [Fresh marked Poisson input after a stopping time](fresh-marked-poisson-input-after-a-stopping-time.md) applies; alternatively, that lemma can be stated for a filtration of which the input's future increments are independent.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, §9.2, p. 92 (generalized service time immediately before eq. (9.5)), applying the successive portions of higher-priority work in §9.1, pp. 90–91, eq. (9.2).
