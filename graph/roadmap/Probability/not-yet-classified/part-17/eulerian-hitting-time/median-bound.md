# Uniform median hitting-time bound

Let $N$ be the number of vertices and $M$ the number of directed darts of a finite weakly
connected multigraph, allowing loops and parallel darts. Assume positive outdegrees and equal
indegree and outdegree at each vertex; different vertices may have different degrees. For
every ordered start-target pair and every integer $t\ge 2(N-1)M$, the target is visited by
time $t$ with probability at least one half. Starting at the target counts as an immediate hit.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.10(3), pp. 44–45, asks for polynomial time in size and maximum degree, using the median definition on p. 35. The edge-count bound and the finite-horizon argument are supplied here; no stationary limiting distribution is assumed.
