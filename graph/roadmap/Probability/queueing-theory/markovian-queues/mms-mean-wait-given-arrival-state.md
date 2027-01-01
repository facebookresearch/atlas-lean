# Mean wait given the arriving customer’s state in the M/M/s queue

Consider a stationary M/M/s queue with a positive integer number $s$ of identical servers, one unlimited first-come, first-served waiting line, and no idle server when someone is waiting. Arrivals are Poisson of rate $\lambda$ with $0<\lambda<s\mu$. Service times are independent exponentials of rate $\mu>0$, independent of the arrival process.

Write $T_i$ for arrival times, $N(T_i-)$ for the total number of customers strictly before arrival $i$ (the left limit of the customer count), and $W_i$ for the time from that arrival to the start of service. Under the stationary arrival law, let $(N_-,W)$ denote the count seen and the wait of a typical arrival. Precisely, for each measurable set $B$ of count–wait pairs (with nonnegative integer counts and nonnegative real waits), $\Pr_{\rm arr}((N_-,W)\in B)$ is the expected number of arrivals with $0<T_i\le 1$ and $(N(T_i-),W_i)\in B$, divided by $\lambda$. Denote expectation under this law by $\mathbb E_{\rm arr}$.

Every integer $n\ge 0$ is seen with positive probability. For each such $n$,

$$
\mathbb E_{\rm arr}[W\mid N_-=n]=
\begin{cases}
0,&n<s,\\
(n-s+1)/(s\mu),&n\ge s.
\end{cases}
$$

In particular, an arrival that sees exactly $s$ customers waits for one completion, even though no one is yet in the waiting line. The arrival law is not defined by this formula when $\lambda=0$.

## Depends on

- [Equilibrium and occupation averages of the M/M/s queue](mms-equilibrium-occupation-averages.md): supplies the stationary customer-count process.

## Proof depends on

- [Poisson arrivals see time averages](../poisson-arrivals-see-time-averages.md): gives the stationary prearrival count probabilities.
- [Balance distribution of the M/M/s queue](mms-balance-distribution.md): all these count probabilities are positive for $\lambda>0$.
- [M/M/s death rate](mms-death-rate.md): while the tagged customer waits, all $s$ servers stay busy, and the next completion is the minimum of $s$ independent rate-$\mu$ exponential residual times. Memorylessness reapplies after each completion. Later arrivals cannot overtake the tagged customer, so exactly $n-s+1$ such completions are needed when $n\ge s$.

## Sources

- Ivo Adan and Jacques Resing, *Queueing Systems* (Eindhoven University of Technology lecture notes, 2015), <https://iadan.win.tue.nl/queueing.pdf>, §5.2, the mean-value derivation following equation (5.3), pp. 44–45; §5.3, conditioning on the state seen at arrival, p. 46; §2.4.3, exponential residual times and minima, p. 13.
