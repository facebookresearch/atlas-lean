# Even facial parity of exceptional transitions

Let $G$ be a finite connected graph with a 2-cell embedding in the sphere and an NS-orientation. Every facial walk of $G$ contains an even number of exceptional transitions, counted at boundary occurrences rather than at distinct vertices. A facial walk of length zero contains no transitions.

## Depends on

- [Embedding in the sphere](../../../../GraphTheory/planar-graphs-and-minors/planar-graphs-of-positive-combinatorial-curvatur/is-spherical.md): the facial walks along which corners are counted.
- [NS-orientation of a spherical map](ns-orientation-of-a-spherical-map.md): the orientation and the definition of an exceptional transition.

## Proof depends on

- A cyclic sequence of two-valued signs has an even number of sign changes, because traversing the whole cycle returns to the starting sign.

## Proof sketch

For each edge traversal in a positive-length facial walk, record whether it agrees with or opposes the orientation of that edge. At a corner with one incoming and one outgoing end, the two successive traversal signs agree. At a corner with two incoming or two outgoing ends, those signs differ. Thus the exceptional transitions are exactly the sign changes, including the change, if any, from the last traversal back to the first.

## Sources

- Bojan Mohar, [Bar-Magnet Polyhedra and NS-Orientations of Maps](https://doi.org/10.1007/s00454-005-1223-x), *Discrete & Computational Geometry* 35 (2006), §2, Claim 1 in the proof of Theorem 2.2 (pp. 483–484).
