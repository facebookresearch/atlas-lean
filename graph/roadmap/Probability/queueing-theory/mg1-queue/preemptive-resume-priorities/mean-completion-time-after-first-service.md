# Completion time after first service

In an M/G/1 queue with $\sum_j\rho_j<1$, where $\rho_j=\lambda_j E[B_j]$, let classes $j=1,\ldots,r$ have independent Poisson arrivals of rates $\lambda_j>0$ and independent service requirements, independent of arrivals, with class-$j$ law $B_j$ of finite positive mean. The unit-rate server gives strict preemptive-resume priority to smaller class indices, first come first served within each class, without switching time or loss of service. The content of the queue at time $0$ is independent of the arrivals and service requirements after time $0$, as it is when the queue starts empty or is stationary.

Fix $k\ge1$. For the $k$th class-$i$ customer to arrive after time $0$, let $C_i$ be the elapsed time **from its first entry into service until departure**. It includes interruptions but not the wait before first service. Set $\sigma_{i-1}=\sum_{j<i}\rho_j$, with $\sigma_0=0$. The mean completion time satisfies

$$
E[C_i]=E[B_i]+\sigma_{i-1}E[C_i],\qquad
E[C_i]=\frac{E[B_i]}{1-\sigma_{i-1}}.
$$

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Poisson arrivals during an independent service time](../poisson-arrivals-during-an-independent-service-time.md)
- [Fresh marked Poisson input after a stopping time](fresh-marked-poisson-input-after-a-stopping-time.md)
- [Fresh start of the marked Poisson input after a stopping time](fresh-start-of-the-marked-poisson-input.md), which makes the higher-priority input process after first service starts independent of the stopped history; conditional on a known length $L$, take its increments over $(0,L]$.
- [Wald's equation](../../../martingales/wald-s-equations/wald-s-equation/wald-equation.md)

## Expansion

The proof follows the source's successive portions of higher-priority work (§9.1, applied in §9.2). Let $T$ be the customer's first-service time and $B_i$ its service requirement, put $S_0=T$ and $W_0=B_i$, and for $n\ge 0$ let $W_{n+1}$ be the work of classes $j<i$ that arrives in $(S_n,S_n+W_n]$ and $S_{n+1}=S_n+W_n$. At $T$, no customer of a class $j<i$ and no earlier class-$i$ customer is present, so until the customer departs the server works only on its remaining requirement and on class-$j$ work, $j<i$, arriving after $T$. That work still to do at $S_n$ is exactly $W_n$, and $S_n$ increases to $T+C_i$, so $C_i=\sum_{n\ge 0}W_n$.

- **One portion.** Condition on the content $X_0$ of the queue at time $0$, which is independent of the input. Then $T$ is a stopping time of the natural filtration $\mathcal F_t$ of the input; $B_i$ is $\mathcal F_T$-measurable, because the input records $V_i$ at the customer's arrival; and $W_n$ is $\mathcal F_{S_n}$-measurable, so every $S_n$ is a stopping time. At $S_n$, [Fresh marked Poisson input after a stopping time](fresh-marked-poisson-input-after-a-stopping-time.md) makes the shifted input a copy of the input independent of $W_n$. By [Poisson arrivals during an independent service time](../poisson-arrivals-during-an-independent-service-time.md), the number $A_j$ of class-$j$ arrivals in $(S_n,S_n+W_n]$ has mean $\lambda_jE[W_n]$; their requirements are i.i.d. with law $B_j$ and independent of $A_j$, so by [Wald's equation](../../../martingales/wald-s-equations/wald-s-equation/wald-equation.md) they add $\lambda_jE[B_j]E[W_n]$ in mean. Hence $E[W_{n+1}]=\sigma_{i-1}E[W_n]$, which is finite by induction from $E[W_0]=E[B_i]$.
- **The sum.** $E[W_n]=\sigma_{i-1}^nE[B_i]$, and monotone convergence gives $E[C_i]=E[B_i]/(1-\sigma_{i-1})$, which is finite and satisfies the first equation.
- **Without the conditioning.** $T$ and the $S_n$ are stopping times of $\sigma(X_0)\vee\mathcal F_t$. [Fresh start of the marked Poisson input after a stopping time](fresh-start-of-the-marked-poisson-input.md) covers the stopping times of this filtration, since $X_0$ is independent of the input, and so makes the shifted input a fresh copy at every $S_n$ without conditioning on $X_0$.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, §9.2, p. 92 (generalized service time immediately before eq. (9.5)), applying the successive portions of higher-priority work in §9.1, pp. 90–91, eq. (9.2).
