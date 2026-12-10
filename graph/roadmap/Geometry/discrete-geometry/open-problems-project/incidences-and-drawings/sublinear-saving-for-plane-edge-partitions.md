# A sublinear saving in plane partitions of complete geometric graphs

There are absolute constants $C>0$ and $n_0\ge 2$ such that for every set $P$ of $n\ge n_0$ planar points in general position, their complete geometric graph admits a partition of its edges into at most

$$n-\frac{n}{2^{C\sqrt{\log_2 n}}}$$

plane subgraphs. The saving guaranteed by this bound is $n/2^{C\sqrt{\log_2 n}}$. This estimate does not give an upper bound of $cn$ for an absolute constant $c<1$.

## Depends on

- [The proper-crossing conflict graph of a complete geometric graph](proper-crossing-conflict-graph.md).

## Proof depends on

Combine the existence of a crossing family of size at least $n/2^{C\sqrt{\log_2 n}}$ with [the plane-tree partition from a crossing family](plane-tree-partitions-from-crossing-families/crossing-family-plane-tree-partition.md). The latter bound is decreasing in the crossing family's size, so use the guaranteed lower bound for that size to obtain the stated upper bound.

## Expansion

Separate Pach, Rubin, and Tardos's crossing-family estimate from the partition argument. Record the separated, nearly avoiding point sets and the regular subdivision into blocks with crossings independent of the representatives. Then state the recurrence for crossing families in §3 that yields the loss $2^{O(\sqrt{\log n})}$. This prerequisite is about complete geometric graphs in general position, with no density assumption on the placement of the vertices.

## Sources

- J. Pach, N. Rubin, and G. Tardos, [*Planar point sets determine many pairwise crossing segments*](https://doi.org/10.1016/j.aim.2021.107779), *Advances in Mathematics* 386 (2021), 107779, Theorem 1.1(i) and §§2–3.
- T. Antić, M. Balko, and B. Vogtenhuber, [*Crossing and Non-Crossing Families*](https://doi.org/10.4230/LIPIcs.GD.2025.19), GD 2025, Theorem 1 and §1.1, which explicitly derives the partition bound.
