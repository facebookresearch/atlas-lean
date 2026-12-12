# Parity embedding of a multigraph on a closed surface

Let $G$ be a finite connected graph, possibly with loops and parallel edges. A **circuit** is a nonempty closed edge path with no repeated edges or repeated vertices other than the closing return. A loop is a circuit of length one; two distinct parallel edges with distinct endpoints give a circuit of length two. Length counts edges.

Let $N$ be a closed surface. A **parity embedding** is an embedding of the topological graph $G$ in $N$ that sends every even circuit to a two-sided curve and every odd circuit to a one-sided curve. Here two-sided and one-sided mean, respectively, that transporting a local orientation around the curve once preserves or reverses it. The orientation-transport condition, not separation of the surface by the curve, defines the sides.

## Depends on

- [Local orientation of a manifold at a point](../../../../../Topology/algebraic-topology/orientation-duality/local-orientation.md).
- [Orientation cover of a manifold](../../../../../Topology/algebraic-topology/orientation-duality/orientation-cover/orientation-double-cover.md), for transport of the two local orientations.

## Proof depends on

This is a definition.

## Sources

- G. Cairns and Y. Nikolayevsky, [*Generalized Thrackle Drawings of Non-bipartite Graphs*](https://doi.org/10.1007/s00454-008-9095-5), *Discrete & Computational Geometry* 41 (2009), 119–134, §1, p. 120 (sidedness and Definition 1), and §2, p. 121 (graph and circuit conventions).
