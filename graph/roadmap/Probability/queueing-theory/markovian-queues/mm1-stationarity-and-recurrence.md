# Stationarity and recurrence of the M/M/1 queue

Let $\lambda\ge 0$ and $\mu>0$. The M/M/1 queue length $X$ is the minimal continuous-time
Markov chain on $\{0,1,2,\ldots\}$ with upward rate $q(n,n+1)=\lambda$ for every $n\ge 0$
and downward rate $q(n,n-1)=\mu$ for $n\ge 1$. All other off-diagonal rates vanish, and each
diagonal entry is minus the total exit rate. The exit rates are bounded by $\lambda+\mu$.
The chain is non-explosive from every initial state.

- If $0<\lambda<\mu$, the chain is irreducible and positive recurrent. With $\rho=\lambda/\mu$,
  its unique stationary law is $\pi_n=(1-\rho)\rho^n$ for $n\ge 0$. From every initial state,
  the law of $X_t$ converges to $\pi$ as $t\to\infty$.
- If $\lambda\ge\mu$, the chain is irreducible but not positive recurrent.
- If $\lambda=0$, the chain jumps only downwards, at rate $\mu$ until it reaches $0$.
  The holding time at $0$ is infinite. The point mass at $0$ is the unique stationary law
  and the limiting law from every initial state.

## Depends on

- [Jump-and-holding-time construction of a minimal CTMC](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md), including the convention at zero exit rate.

## Proof depends on

- [Non-explosion criteria for countable chains](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/non-explosion-criteria-and-kolmogorov-equations.md), criterion 2(a) for bounded exit rates.
- [Balance distribution of the M/M/1 queue](mm1-balance-distribution.md): the relations $\lambda\pi_n=\mu\pi_{n+1}$ for $n\ge 0$ have a probability solution exactly when $\lambda<\mu$.
- [Invariant laws and positive recurrence for countable continuous-time chains](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/positive-recurrence-and-invariance-for-countable-ctmcs.md), for $\lambda>0$ only.
- [Total-variation convergence to equilibrium](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/total-variation-convergence-for-countable-ctmcs.md), for $0<\lambda<\mu$.

## Background

- [Non-explosion of the jump–hold chain](../../../Chemistry/chemical-kinetics/non-explosion-of-stochastic-reaction-networks/ae-tendsto-jump-time-at-top.md) is a Foster–Lyapunov criterion for strictly positive holding rates. The M/M/1 case with $\lambda=0$ has an infinite hold at $0$.

## Sources

- [K. Sigman, *Continuous-time Markov chains*, Columbia University lecture notes, 2009 (§1.6, §1.8 Proposition 1.1, §1.10 Proposition 1.2, §1.12 Theorem 1.1 and the M/M/1 example (22)–(25))][sigman2009ctmc] (not read; unverified).
- [I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology lecture notes, 2015 (§§4.2–4.3)][adanresing2015queueing] (not read; unverified).

[sigman2009ctmc]: http://www.columbia.edu/~ks20/stochastic-I/stochastic-I-CTMC.pdf
[adanresing2015queueing]: https://www.win.tue.nl/~iadan/queueing.pdf
