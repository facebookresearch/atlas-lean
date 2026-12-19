# A stationary version of a regenerative process

Let $X$ take values in a metric state space with its Borel sets, with right-continuous paths having left limits. Start the process at a regeneration time, and suppose its cycles, each consisting of its duration and its path up to but not including the next regeneration, are independent and identically distributed. Let $C>0$ be the duration of an ordinary cycle, with $0<E[C]<\infty$.

There is a stationary delayed version $X^*$ of $X$: after its initial delay cycle the process has the ordinary i.i.d. cycles, and for every $s\ge 0$ its shifted path $(X^*(s+t))_{t\ge 0}$ has the same law as $(X^*(t))_{t\ge 0}$. The initial delay is the remainder of a cycle sampled with probability proportional to its length and then observed from a uniformly chosen time within that cycle. Its one-time law is the normalized cycle occupation measure: for every measurable set $A$,

$$
P(X^*(0)\in A)=\frac{E\!\left[\int_0^C \mathbf 1_{\{X(t)\in A\}}\,dt\right]}{E[C]}.
$$

No non-lattice assumption is made for existence of this process. This is stationarity of the entire delayed process, not a convergence assertion for $X(t)$ from a regeneration time.

## Depends on

- [Renewal processes](renewal-processes.md): the successive regeneration times are renewal epochs.

## Proof depends on

- [Renewal-reward theorem](renewal-reward-theorem.md): the initial delay-cycle law is obtained from the cycle reward given by time spent with a specified remaining path.

## Sources

- K. Sigman, [*Regenerative Processes*](https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-RP.pdf), Columbia University, 2009, §1 (i.i.d. cycles and positive recurrence), §2, Corollary 2.1 (cycle occupation), and §2.4, equations (10)–(11) (the initial delay-cycle law and stationarity of the whole shifted process).
