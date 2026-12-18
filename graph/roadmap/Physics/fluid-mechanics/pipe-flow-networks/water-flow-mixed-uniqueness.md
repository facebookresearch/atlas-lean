# Uniqueness with fixed reservoir heads and net inflows at the remaining nodes

Let a finite pipe network be connected after ignoring arc directions. Fix the nodal heads on a nonempty set $R$ of nodes and the net inflows at all nodes outside $R$. Fix all pump statuses and speeds. Each running pump supplies the specified decreasing quadratic gain over its admissible flow interval. Each passive pipe, including the open lossy bypass of a stopped pump, has drop $c_e q|q|$ for signed flow $q$ and a fixed coefficient $c_e>0$.

There is at most one steady state with these data. Uniqueness concerns the arc flows, the heads outside $R$ and the net inflows on $R$. It does not assert that any particular data are feasible.

## Depends on

- [Steady water flow with prescribed pump settings and reservoir data](supplied-head-equations.md)
- [Signed head drop for a pipe, running pump or lossy bypass](pipe-and-pump-head-drop.md)

## Proof depends on

- [Flow order agrees with head-drop order on an admissible arc](pipe-and-pump-drop-order.md)
- [Either flows or heads determine a water state with a reference head](water-state-from-heads-or-flows.md)
- The matrix transpose pairing (`Matrix.dotProduct_transpose_mulVec` in Mathlib).

## Sources

- M. K. Singh and V. Kekatos, [*On the Flow Problem in Water Distribution Networks: Uniqueness and Solvers*](https://doi.org/10.1109/TCNS.2020.3029150), *IEEE Transactions on Control of Network Systems* **8** (2021), no. 1, 462–474. Locations in [arXiv:1901.03676v2](https://arxiv.org/pdf/1901.03676v2): §III, Proposition 1 and its proof outline, p. 4, with (2), (3) and (5) on p. 2 and the lossy bypass option on p. 3.
