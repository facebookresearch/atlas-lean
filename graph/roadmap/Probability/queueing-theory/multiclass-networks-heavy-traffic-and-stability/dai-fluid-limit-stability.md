# Dai's fluid-limit criterion for stability of multiclass networks

If every fluid limit of a multiclass queueing network empties in finite time, then the network is positive Harris recurrent.

**Theorem (Dai's fluid-limit criterion).** Consider an open multiclass queueing network with $J$ stations and $K$ customer classes under a head-of-the-line, non-idling service discipline, with i.i.d. exogenous interarrival times, i.i.d. service times for each class, and Markovian routing, all mutually independent, with finite means. Assume the interarrival distributions are unbounded and spread out (some convolution power has a nontrivial absolutely continuous part). Let $X$ be the Markov process of queue lengths and residual times, and for initial states $x$ with $|x|\to\infty$ consider the fluid-scaled processes $\bar X^x(t)=|x|^{-1}X^x(|x|t)$. If the associated fluid model is stable, i.e. there is $\delta>0$ such that every fluid limit $\bar Q$ with $|\bar Q(0)|=1$ satisfies $\bar Q(t)=0$ for $t\ge\delta$, then $X$ is positive Harris recurrent.

## Expansion

Define the state of the network, including residual interarrival and service times, and the fluid-scaled processes. Show via functional laws of large numbers that fluid-scaled processes are tight and their limits satisfy the fluid model equations. Deduce from fluid stability a multiplicative drift condition: the norm of the state at a time proportional to the initial norm is a fraction of it in expectation. Apply the Foster-Lyapunov criterion for general state spaces, using the spread-out assumption to make compact sets petite.

## Depends on

- [Open Jackson network with single servers](../product-form-networks/open-jackson-network.md)
- [Harris recurrence on a general state space](../../markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/harris-recurrence-general-state-space.md)

## Proof depends on

- [Foster's criterion for positive recurrence](../../markov-chains/foster-lyapunov-criteria/foster-s-criterion-for-positive-recurrence.md)
- [Functional law of large numbers for the unit Poisson process](../../point-processes/poisson-processes/functional-lln-and-clt-for-the-unit-poisson-proc.md)
- [Harris recurrence on a general state space](../../markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/harris-recurrence-general-state-space.md)

## Sources

- J. G. Dai, On positive Harris recurrence of multiclass queueing networks: a unified approach via fluid limit models, Annals of Applied Probability 5 (1995), 49-77, <https://doi.org/10.1214/aoap/1177004828>.
