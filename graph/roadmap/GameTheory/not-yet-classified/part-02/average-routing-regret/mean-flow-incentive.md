# Aggregate routing regret bounds the incentive to switch at the average flow

Let finitely many nonempty days of single-commodity flows route one unit of demand, on finite
nonempty paths with nondecreasing affine edge latencies. If mean user cost minus the best
fixed path's mean latency is at most $\varepsilon$, then the mean flow is feasible and its
average user saves at most $\varepsilon$ by switching to a cheapest path. Regret is the sum of
this nonnegative saving and the slope-weighted edge-load variances.

## Sources

- A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf), *Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.18, pp. 25–26 of the author-hosted chapter, gives the mean-flow incentive bound for linear latencies and one unit of traffic between a single pair of terminals. The exact decomposition with affine intercepts on abstract path sets and the explicit finite-sample variance term are proved here.
