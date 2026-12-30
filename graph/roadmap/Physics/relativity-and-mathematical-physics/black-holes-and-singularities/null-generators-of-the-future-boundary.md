# Null generators of the boundary of the causal future

The boundary in the Penrose argument is $H=\partial J^+(S)$, where $J^+(S)$ is the
causal future of the closed trapped surface $S$. Two separate issues are the local
topology of $H$ and the way a point of $H$ outside $S$ can be reached from $S$.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Global hyperbolicity in the causal hierarchy](../causal-hierarchy-and-einstein-cauchy-problem/lorentzian-causal-hierarchy.md)
- [Chronological and causal futures](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md)
- [Spacelike immersions](is-spacelike-immersion.md)
- [Null normals in codimension two](null-normal-geometry.md)

## Proof depends on

- [Geroch–Bernal–Sánchez splitting](../causal-hierarchy-and-einstein-cauchy-problem/geroch-bernal-sanchez-splitting-theorem.md)
- [Attainment of a minimum on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)

## Expansion

Work in the connected, globally hyperbolic spacetime of the Penrose argument.

1. Establish closedness of $J^+(S)$ for the compact initial set. For nonemptiness
   of $H$, examine a point minimizing a Cauchy time function on $S$.
2. Establish achronality, meaning that no two points of $H$ can be joined by a
   timelike curve. Construct local graphs along timelike lines to obtain charts
   for a topological hypersurface without boundary.
3. For $q\in H\setminus S$, seek a future null geodesic segment contained in $H$
   from some $p\in S$ to $q$. Justify both nullness and initial orthogonality to
   $S$. Treat $H\cap S$ separately, without assuming $S\subseteq H$.

## Sources

- Causal relations and time function: ATLAS, [chronological and causal futures](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md), definitions 1–2, and [smooth orthogonal splitting](../causal-hierarchy-and-einstein-cauchy-problem/geroch-bernal-sanchez-splitting-theorem.md), condition 3.
- Minimum step only: Mathlib, `IsCompact.exists_isMinOn` in `Mathlib.Topology.Order.Compact`.
- Background to the Penrose argument: E. Witten, *Light rays, singularities, and all that*, Reviews of Modern Physics 92 (2020), 045004, arXiv:1901.03928v6, §5.6 (not read; unverified).
