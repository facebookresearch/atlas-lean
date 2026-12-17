# Adding roads raises equilibrium latency by at most a factor of $4/3$

Let both networks
have finitely many roads and paths, with a finite set of commodities, and suppose the augmented
network has latencies $a_e x+b_e$ with $a_e,b_e\ge 0$. For the same demand vector, the total
latency of a feasible Wardrop flow in the augmented network is at most $4/3$ times the total
latency of any feasible old flow, in particular any old equilibrium.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §8.1.2, Corollary 8.1.10, p. 153, states the factor $4/3$ for Nash latency after adding roads in the unit-demand single-commodity setting. Its proof compares optimal costs by inclusion. The finite multicommodity bound against any feasible old flow at common demand is proved here.
