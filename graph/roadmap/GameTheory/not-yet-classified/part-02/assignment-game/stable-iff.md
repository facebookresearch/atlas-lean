# Stability and optimality in the assignment game

Let finitely many buyers $i$ and
equally many sellers $j$ have values $v_{ij} \ge 0$, and let $(M, u, p)$ be an outcome: $M$
matches each buyer to at most one seller and each seller to at most one buyer, the utilities
$u_i$ and prices $p_j$ are nonnegative, $u_i + p_j = v_{ij}$ for every matched pair $(i, j)$, and
every unmatched agent gets zero. Then $v_{ij} \le u_i + p_j$ for every buyer $i$ and seller $j$
(the outcome is stable) if and only if $M$ has the largest total value $\sum_{(i, j) \in M} v_{ij}$
among all such matchings and $(u, p)$ is a minimum cover. Here a cover is a pair of nonnegative
vectors $(u', p')$ with $v_{ij} \le u'_i + p'_j$ for all $i$ and $j$, and a minimum cover is a
cover whose total $\sum_i u_i + \sum_j p_j$ is at most that of every cover. The equivalence for a
given outcome does not use the signs of the values.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors’ version of 13 December 2016, Proposition 17.5.2, p. 306, for nonnegative values and zero outside options. The observation that the equivalence proof for a given outcome need not use the sign of the values is ours; the theorem stated here retains the sign hypothesis.
