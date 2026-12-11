# A $\Delta$-complex structure

Let $X$ be a topological space. Write $\Delta^n$ for the standard simplex with vertices in their coordinate order: its $n+1$ nonnegative real coordinates sum to one. Its open simplex consists of points with all coordinates positive. Identify each codimension-one face with $\Delta^{n-1}$ by the affine map that skips the omitted vertex and preserves the order of the others.

A $\Delta$-complex structure on $X$ consists of continuous characteristic maps $\sigma_\alpha\colon\Delta^{n_\alpha}\to X$, with these three properties:

1. Restrict each map to its open simplex. These restrictions are injective, and their images partition $X$.
2. For every characteristic simplex of positive dimension, its restriction to each codimension-one face, with the identification just specified, is a characteristic map of the structure.
3. A subset of $X$ is open exactly when its inverse image under every characteristic map is open in the domain simplex.

The structure is *finite* when it has only finitely many characteristic simplices in total. Injectivity is required on each open simplex, not on its entire closed simplex; distinct faces of a simplex may have the same characteristic map.

## Depends on

- [Weight vectors of the standard simplex](../../../../../Geometry/convex-geometry/convex-spaces/the-standard-simplex/mem-range-weights-iff.md)
- [Continuous maps](../../../../topological-spaces/continuous-map.md)
- [Finite sets](../../../../../SetTheory/finite-sets/finite-set.md)

## Sources

- [Allen Hatcher, *Algebraic Topology*, author's online edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=112), §2.1, printed pp. 103–104 (ordered simplices, characteristic maps, topology, and examples with identified faces).
