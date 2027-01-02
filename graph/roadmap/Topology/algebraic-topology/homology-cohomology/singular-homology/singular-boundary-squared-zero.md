# The singular boundary homomorphisms of a topological space satisfy $\partial_n \circ \partial_{n+1} = 0$

Let $X$ be a topological space, and let $\partial_n\colon C_n(X) \to C_{n-1}(X)$ be the singular boundary homomorphisms on the singular chain groups of $X$. Then $\partial_n \circ \partial_{n+1} = 0$ for every integer $n$.

## Proof sketch

It suffices to check on a singular $(n+1)$-simplex $\sigma$. Expanding $\partial_n \partial_{n+1} \sigma$, each term is $\pm\sigma$ restricted to the face obtained by deleting two vertices $v_i, v_j$ with $i < j$. Since the order-preserving identifications of faces of the standard simplex compose to the order-preserving identification, this face arises once by deleting $v_i$ and then $v_j$, with sign $(-1)^i(-1)^{j-1}$, and once by deleting $v_j$ and then $v_i$, with sign $(-1)^j(-1)^i$. The two terms cancel.

## Depends on

- [Singular chain complex functor](../singular-chain-complex-functor.md)
- [Topological space](../../../topological-spaces/topological-space.md)

## Proof depends on

- [The standard simplex](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/the-standard-simplex/nonnegative-coordinates-with-unit-sum.md)
- [The image of the map of standard simplices induced by a map of vertices](../../../../Geometry/convex-geometry/convex-spaces/the-standard-simplex/image-of-the-map-induced-by-a-vertex-map.md)
- [An injective map of vertices induces an injective map of standard simplices](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/operations-on-finite-distributions-in-the-standa/unique-preimage-of-injective.md)
- [The two composites of order-preserving injections that omit the same two vertices are equal](../../../not-yet-classified/alternating-face-map-complex/comp.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
