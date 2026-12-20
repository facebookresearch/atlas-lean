# Clipped first-hit tail sums on an Eulerian multigraph

Let the finite nonempty graph of directed natural multiplicities be weakly connected, have
positive outdegrees and equal indegree and outdegree at each vertex. For a start $i$, target
$z$ and every horizon $T$, the sum of the probabilities of having missed $z$ through time $k$
for $0\le k\lt T$ is at most $(N-1)M$, where $M$ is the total number of directed darts. The
bound is uniform over $T$; the target at time zero counts as a visit.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.10(3), pp. 44–45, asks for a polynomial hitting time. The finite tail-sum inequality and its constant are obtained here from cut flux.
