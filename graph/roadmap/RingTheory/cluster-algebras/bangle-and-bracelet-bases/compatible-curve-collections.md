# Bangles, bracelets and compatible curve collections

Let $(S,M)$ be a [marked surface without punctures](marked-surface-without-punctures.md). Its curves are the [arcs](arcs-of-a-marked-surface.md), the [essential loops](essential-loops-of-a-marked-surface.md) and the [bangles and bracelets](bangles-and-bracelets-of-an-essential-loop.md) of the loops.

The two families index products by finite multisets of curves:

- $\mathcal C^\circ(S,M)$ consists of noncrossing collections of arcs and essential loops. Repeated copies are allowed; $k$ copies of one loop constitute a bangle.
- $\mathcal C(S,M)$ consists of collections of arcs and bracelets. No crossing is allowed except a bracelet’s own self-crossings. For each underlying essential loop $\zeta$, the collection contains at most one bracelet on $\zeta$: it has a single multiplicity $k$ and occurs only once. Arcs may still be repeated.

Two curves do not cross if they can be made disjoint, apart from common endpoints, when each of them is moved within its class: by isotopy for an arc or an essential loop, and by homotopy of closed curves in the interior of $S$ for a bracelet. So parallel copies of one arc or of one loop do not cross. The test is made for every two members of a collection, and the $k-1$ self-crossings of a $k$-bracelet do not count. The empty collection belongs to both families.

## Depends on

- [Marked surface without punctures](marked-surface-without-punctures.md)
- [Arcs of a marked surface](arcs-of-a-marked-surface.md)
- [Essential loops of a marked surface](essential-loops-of-a-marked-surface.md)
- [Bangles and bracelets of an essential loop](bangles-and-bracelets-of-an-essential-loop.md)
- [Homotopy of continuous maps](../../../Topology/algebraic-topology/homotopy-theory/homotopy.md), for the homotopies of closed curves in the condition on bracelets.
- [Multiset construction for unlabelled classes](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/symbolic-methods-and-marked-parameters/ordinary-symbolic-method/multiset-construction.md), for recording each component with its multiplicity rather than ordering the components.

## Expansion

The surface, the arcs, the essential loops, and the bangles and bracelets have pages, listed above, and so have the [triangulations](triangulations-of-a-marked-surface.md). It remains to compare the two families with the cited definitions.

## Sources

- G. Musiker, R. Schiffler and L. Williams, [*Bases for cluster algebras from surfaces*](https://doi.org/10.1112/S0010437X12000450), *Compositio Mathematica* **149** (2013), no. 2, 217–263. Locators for [arXiv:1110.4364v2](https://arxiv.org/pdf/1110.4364v2): Definitions 2.14–2.17, pp. 9–10 (surfaces, arcs and triangulations); Definitions 2.28–2.30, p. 12 (loops and multicurves); Definitions 3.16–3.18, p. 21 (bangles, bracelets and compatibility).
