# Bangles, bracelets and compatible curve collections

Take a connected, oriented Riemann surface $S$ whose boundary is nonempty. Choose finitely many marked points $M\subseteq\partial S$, including at least one on each boundary component. There are no interior marked points (punctures). Exclude a disk with one, two or three marked points.

An **arc** is taken up to isotopy fixing the marked points. Its endpoints are in $M$ and may coincide. Its interior avoids the boundary; it has no self-crossing and cuts out neither a monogon nor a bigon. A boundary segment runs along the boundary between successive marked points; it is not an arc. Two arcs are compatible when their interiors can be made disjoint by isotopy; sharing an endpoint is allowed. A triangulation consists of a maximal family of pairwise compatible arcs together with the boundary segments.

An **essential loop** is a closed curve in the interior of $S$ that has no self-crossings and cannot be contracted to a point. For such a loop $\zeta$ and $k\ge 1$, its **$k$-bangle** consists of $k$ disjoint copies isotopic to $\zeta$. Its **$k$-bracelet** is a single closed curve obtained by traversing $\zeta$ successively $k$ times, drawn with $k-1$ self-crossings. At $k=1$ both are $\zeta$.

The two families index products by finite multisets of curves:

- $\mathcal C^\circ(S,M)$ consists of noncrossing collections of arcs and essential loops. Repeated copies are allowed; $k$ copies of one loop constitute a bangle.
- $\mathcal C(S,M)$ consists of collections of arcs and bracelets. No crossing is allowed except a bracelet’s own self-crossings. For each underlying essential loop $\zeta$, the collection contains at most one bracelet on $\zeta$: it has a single multiplicity $k$ and occurs only once. Arcs may still be repeated.

## Depends on

- Musiker–Schiffler–Williams, §§2.3–2.4 (arXiv v2, pp. 9–12), for bordered marked surfaces, isotopy of arcs, intersection numbers and multicurves.
- [Manifold With Boundary](../../../Biology/systems-biology/chemical-reaction-network-theory/manifold-with-boundary.md), for the surface $S$, its boundary components and its interior (dimension 2).
- [Homotopy of continuous maps](../../../Topology/algebraic-topology/homotopy-theory/homotopy.md), for the condition that an essential loop is not homotopic to a constant loop.
- [Multiset construction for unlabelled classes](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/symbolic-methods-and-marked-parameters/ordinary-symbolic-method/multiset-construction.md), for recording each component with its multiplicity rather than ordering the components.

## Expansion

For each loop isotopy class, distinguish the number of components in a bangle from the number of traversals by a bracelet. Compatibility of different components is tested separately from the prescribed self-crossings of a bracelet.

## Sources

- G. Musiker, R. Schiffler and L. Williams, [*Bases for cluster algebras from surfaces*](https://doi.org/10.1112/S0010437X12000450), *Compositio Mathematica* **149** (2013), no. 2, 217–263. Locators for [arXiv:1110.4364v2](https://arxiv.org/pdf/1110.4364v2): Definitions 2.14–2.17, pp. 9–10 (surfaces, arcs and triangulations); Definitions 2.28–2.30, p. 12 (loops and multicurves); Definitions 3.16–3.18, p. 21 (bangles, bracelets and compatibility).
