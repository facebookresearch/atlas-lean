# Efficiency bound for a Wardrop flow with a uniform fraction of unused capacity

Consider a finite nonatomic routing network with finitely many commodities and paths, positive
real edge capacities, and per-unit latency $1/(c_e-x)$ below capacity. A nonnegative path flow
$f$ meets each demand; each used path has least latency among its commodity's paths. Suppose
$0\lt \beta\le1$ and the equilibrium load on each edge is at most $(1-\beta)c_e$. Then the total
latency of $f$ is finite and at most $(1+1/\sqrt\beta)/2$ times the cost of every real comparison
flow. A flow violating nonnegativity or demand, or reaching any capacity, has infinite cost.
The real-valued network latencies need not satisfy any condition outside their physical domain.

## Sources

- Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.5, p. 166 (reciprocal latencies and the unused-capacity hypothesis). The positive-factor inequality, with explicit parameter range, finite multicommodity path sets and infinite-cost comparisons, is proved here.
