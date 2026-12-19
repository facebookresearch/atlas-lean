# Mean duration of an M/G/1 busy period

Consider a work-conserving, first-come first-served single server with Poisson arrivals of rate $\lambda>0$ and independent and identically distributed nonnegative service durations with law $B$, independent of the arrivals, with $0<\mathbb E[B]<\infty$ and $\rho=\lambda\mathbb E[B]<1$. A busy period is an interval of uninterrupted service begun by an arrival to an empty system, and its end is the next time the system is empty. Then the mean duration $\mathbb E[D]$ of a busy period is

$$
\mathbb E[D]=\frac{\mathbb E[B]}{1-\rho}.
$$

The long-run fraction of busy time is $\mathbb E[D]/(\mathbb E[D]+1/\lambda)=\rho$. For an exponential service time of rate $\mu$ this gives $\mathbb E[D]=(1/\mu)/(1-\rho)$.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Renewal-reward theorem](../../point-processes/renewal-processes/renewal-reward-theorem.md): the long-run fraction of busy time is $\mathbb E[D]/(\mathbb E[D]+1/\lambda)$.
- [Regeneration of busy and idle periods in the M/G/1 queue](regeneration-of-mg1-busy-and-idle-periods.md): the renewal argument uses the cycle structure of busy and idle periods covered there. That page is a node still to expand, and this link does not say its open claim has been settled.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://www.win.tue.nl/~iadan/queueing.pdf), lecture notes, Eindhoven University of Technology: Chapter 7, p. 61, for the M/G/1 setting (Poisson arrivals, service in order of arrival, independent identically distributed service times, $\rho=\lambda\mathbb E[B]<1$); §7.9, p. 73, equation (7.18), where the mean busy period of the M/G/1 queue is determined "in exactly the same way" as in §4.6.1; §4.6.1, p. 38, for the ratio of the mean busy period to the mean cycle length, which equals the fraction of time the server works, and for the case of exponential service.
