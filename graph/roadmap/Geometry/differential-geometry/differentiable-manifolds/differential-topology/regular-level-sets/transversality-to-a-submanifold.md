# Transversality to a submanifold

Let $f:M\to N$ be a smooth map between finite-dimensional, Hausdorff, second-countable real smooth manifolds. Allow $M$ to have smooth boundary. Let $S\subseteq N$ be an embedded smooth submanifold, with both $N$ and $S$ without boundary. Regard $T_yS$ as a subspace of $T_yN$ by the differential of inclusion.

At a point $x$ with $y=f(x)\in S$, the map $f$ is **transverse to $S$ at $x$** if

$$
df_x(T_xM)+T_yS=T_yN.
$$

This is a sum of subspaces, not necessarily a direct sum. The notation $f\pitchfork S$ means that the condition holds at every $x\in f^{-1}(S)$, vacuously if this set is empty. At a boundary point the condition uses all of $T_xM$; transversality of $f|_{\partial M}$ is a separate condition.

## Depends on

- [The differential at a point](../../derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)
- [Smooth embeddings](../smooth-embeddings/smooth-embedding.md)
- [Boundary of a manifold](../../smooth-structures/interior-and-boundary-of-a-manifold/boundary-of-a-manifold.md)

## Proof depends on

None. This is a definition.

## Sources

- Frédéric Paulin, *Groupes et géométries*, Paris-Saclay and Institut Polytechnique de Paris, 2026–27, p. 12, paragraph before Proposition 0.4 (not read; unverified).
- Marco Gualtieri, [*Geometry and Topology I*](https://www.math.utoronto.ca/mgualt/courses/MAT1300F-2012/docs/1300-2012-notes.pdf#page=21), University of Toronto, 2012, Definition 3.4 and Proposition 3.8, pp. 21–22, with the inclusion of $S$ as second map.
