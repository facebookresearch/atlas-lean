# Product-form stationary distribution of an open Jackson network

In an open Jackson network with single servers, let $\Lambda$ be the unique solution of the traffic equations and suppose $\Lambda_i<\mu_i$ for every station $i$. Immediate feedback to the same station is allowed. With $\rho_i=\Lambda_i/\mu_i$, the queue-length chain has a unique stationary distribution, the Jackson product law

$$
\pi(n)=\prod_{i=1}^N (1-\rho_i)\rho_i^{n_i}
\qquad(n\in\mathbb Z_{\ge0}^N).
$$

In particular, under this law the counts at a fixed time are independent, with station $i$ having geometric mass $(1-\rho_i)\rho_i^k$ at $k\in\mathbb Z_{\ge0}$. This is independence across stations at a fixed time, not a claim that the queue-length processes are independent.

## Depends on

- [Queue-length chain of an open Jackson network](open-jackson-queue-length-chain.md)
- [Unique traffic solution for an open Jackson network](open-jackson-traffic-solution.md)
- [Product weights for an open Jackson network](open-jackson-product-weights.md)

## Proof depends on

- [Normalization of the geometric law](../../distributions/discrete/geometric-distribution/has-sum-geometric-trials-pmf.md): each marginal is the trial law shifted down by one.
- [Balance distribution of the M/M/1 queue](../markovian-queues/mm1-balance-distribution.md): the adjacent-state identity for the isolated queue with arrival rate $\Lambda_i$ and service rate $\mu_i$.
- [Invariant laws and positive recurrence for countable continuous-time chains](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/positive-recurrence-and-invariance-for-countable-ctmcs.md): global balance gives stationarity and uniqueness for the irreducible, non-explosive chain.

## Expansion

Link the normalization of the finite product and a direct global-balance verification under $\Lambda_i<\mu_i$ for all stations, using the traffic-solution page for nonnegativity. Distinguish same-station completions from off-diagonal transitions and use identities that do not divide by $\Lambda_i$.

## Sources

- H. Daduna, [*Stochastic Networks with Product Form Equilibrium*](https://doi.org/10.1016/S0169-7161(01)19013-9), *Handbook of Statistics* 19 (2001), Definition 2.5, Theorem 2.6, equations (2)–(3), and Remark 2.7, pp. 313–314: the general routing hypotheses, stability inequalities, stationary product law and fixed-time independence, with one server per station.
- L. Breuer and D. Baum, [*An Introduction to Queueing Theory and Matrix-Analytic Methods*](https://doi.org/10.1007/1-4020-3631-0_5), Springer (2005), Chapter 5, §2, pp. 82–84, Theorem 5.12 and equation (5.13): the product form and the direct global-balance proof in their Jackson-network model.
- O. J. Boxma, [*Stochastic Performance Modelling*](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), Eindhoven University of Technology lecture notes (January 5, 2017), §§7.2 and 7.5, equations (7.9)–(7.10): the single-server product formula and the traffic equations in the same notation.
