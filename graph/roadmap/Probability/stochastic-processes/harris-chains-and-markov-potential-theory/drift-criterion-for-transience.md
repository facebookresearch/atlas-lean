# Drift criterion for transience of Markov chains

A bounded function that is subharmonic outside one of its sublevel sets, with that sublevel set and its complement both charged by the maximal irreducibility measure, certifies transience, and conversely.

**Theorem (drift criterion for transience).** Let $P$ be a $\psi$-irreducible Markov kernel on a countably generated measurable space $(\mathsf X,\mathcal B)$, where $\psi$ is a maximal irreducibility measure, and write $PV(x)=\int V(y)\,P(x,dy)$. The chain is transient if and only if there exist a bounded measurable function $V:\mathsf X\to[0,\infty)$ and a number $r\ge0$ such that

$$\psi\bigl(\{V\le r\}\bigr)>0,\qquad \psi\bigl(\{V>r\}\bigr)>0,\qquad PV(x)\ge V(x)\quad\text{for all }x\in\{V>r\}.$$

## Expansion

Let C be the sublevel set {V <= r} and tau_C = inf{n >= 1 : X_n in C}. For the sufficient direction, V stopped at tau_C is a bounded submartingale from any start x in {V > r}, so by optional stopping the probability of never entering C is at least (V(x) - r)/(sup V - r) > 0 for every x in {V > r}, a psi-positive set. In the recurrence alternative of the recurrence-transience dichotomy, a psi-positive set C is hit almost surely from psi-almost every starting state, which fails on the psi-positive set {V > r}; hence the chain is transient. For the converse, take a psi-positive petite set C such that the probability L(x) of ever hitting C, with the hitting time counting time zero, is less than one on a psi-positive set; set V = 1 - L, which vanishes on C, satisfies PV >= V off C, and has psi({V > 0}) > 0, and take r = 0.

## Depends on

- [Harris recurrence on a general state space](../../markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/harris-recurrence-general-state-space.md)
- [Irreducibility, petite sets and aperiodicity](../../markov-chains/foster-lyapunov-criteria/geometric-ergodicity-of-irreducible-chains/irreducibility-petite-sets-and-aperiodicity.md)

## Proof depends on

- [Optional stopping for martingales at two bounded stopping times](../../martingales/optional-stopping-theorem/expected-stopped-value-eq.md)
- [Harris recurrence on a general state space](../../markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/harris-recurrence-general-state-space.md)

## Sources

- S. P. Meyn and R. L. Tweedie, Markov Chains and Stochastic Stability, 2nd ed., Cambridge University Press (2009), Chapter 8, Section 8.4, <https://doi.org/10.1017/CBO9780511626630>.
