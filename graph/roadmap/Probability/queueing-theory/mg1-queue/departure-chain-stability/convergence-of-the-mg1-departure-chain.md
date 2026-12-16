# Convergence of the M/G/1 departure chain

Consider a work-conserving, first-come first-served queue with one server and unlimited waiting space. Arrivals form a Poisson process of rate $\lambda>0$; service times are independent copies of a nonnegative random variable $B$, independent of arrivals, with $0<E[B]<\infty$. Write $X_k$ for the number left in the system just after departure $k$. Suppose $\rho=\lambda E[B]<1$ and let $(d_j)_{j\ge0}$ be the unique stationary probability of the departure chain.

From each initial state $i\ge0$, for every $j\ge0$,

$$
\lim_{k\to\infty} P(X_k=j\mid X_0=i)=d_j,
$$

where the conditional notation denotes the transition law started at $i$. This is a limit along successive departures, not a claim about time-stationary or arrival sampling laws.

## Depends on

- [The embedded Markov chain of the M/G/1 queue](../the-embedded-markov-chain-of-the-mg1-queue.md)
- [Positive recurrence and the empty state of the M/G/1 departure chain](positive-recurrence-and-empty-state-of-the-mg1-departure-chain.md)

## Proof depends on

- [Poisson arrivals during an independent service time](../poisson-arrivals-during-an-independent-service-time.md): their count has positive probability at every nonnegative integer, which gives irreducibility and the self-loop at state zero.
- [Convergence of an aperiodic countable Markov chain to stationarity](../../../markov-chains/foster-lyapunov-criteria/convergence-of-aperiodic-countable-markov-chains.md)

## Sources

- W. Whitt, [*The M/G/1 Queue*](https://www.columbia.edu/~ww2040/6711F12/lect1101.pdf), November 1, 2012, p. 1, Theorem 0.1 and the preceding discussion for irreducibility, aperiodicity, and the departure-chain limit; p. 2, Steps 1–2, for the transition probabilities.
- I. Adan and J. Resing, [*Queueing Systems*](https://www.win.tue.nl/~iadan/queueing.pdf), March 26, 2015, §7.2, p. 63, for the departure transition matrix and the point probabilities in the limit.
