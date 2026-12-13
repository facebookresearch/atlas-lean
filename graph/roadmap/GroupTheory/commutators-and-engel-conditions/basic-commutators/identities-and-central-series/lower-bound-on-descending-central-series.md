# The lower central series bounds every descending central series

Let $(B_n)_{n\ge 0}$ be subgroups of a group $G$ with $B_0=G$. Suppose that for every $n\ge 0$, $x\in B_n$ and $g\in G$, the commutator $[x,g]$ lies in $B_{n+1}$. Put $L_0=G$ and $L_{n+1}=[L_n,G]$. Then $L_n\le B_n$ for every $n\ge 0$.

## Related results

For the centrality criterion for normal chains, see [Testing a central series by commutators](commutator-test-for-a-central-series.md). For finite termination, see [A group is nilpotent exactly when its lower central series reaches the identity](../../criteria-for-nilpotency/central-series-and-nilpotent-groups/a-group-is-nilpotent-exactly-when-its-lower-central-series-reaches-the-identity.md).

## Sources

- K. Conrad, [*Subgroup series I*](https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf), June 2025, §4, Theorem 4.3, p. 7, and Theorem 4.22, p. 10 (the special case of a descending normal chain with central factors).
- The Mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Subgroup.descending_central_series_ge_lower`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent/LowerCentralSeries.lean#L131 "Subgroup.descending_central_series_ge_lower").
