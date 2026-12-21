# The upper central series bounds every ascending central series

Let $(A_n)_{n\ge 0}$ be subgroups of a group $G$ with $A_0=1$. Suppose that for every $n\ge 0$, $x\in A_{n+1}$ and $g\in G$, the commutator $[x,g]$ lies in $A_n$. Then $A_n\le Z_n(G)$ for every $n\ge 0$, where $Z_n(G)$ is the $n$th upper central term, starting with $Z_0(G)=1$.

## Related results

For the centrality criterion for normal chains, see [Testing a central series by commutators](commutator-test-for-a-central-series.md). For finite termination, see [Nilpotent group](../../nilpotent-group.md).

## Sources

- K. Conrad, [*Subgroup series I*](https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf), June 2025, §4, Theorem 4.3, p. 7, Definition 4.23, p. 11, and Theorem 4.27, p. 12 (the special case of an ascending normal chain with central factors).
- The Mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Subgroup.ascending_central_series_le_upper`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L282 "Subgroup.ascending_central_series_le_upper").
