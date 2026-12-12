# Mod-two self-intersection criterion for a parity embedding

Let $e$ embed a finite connected graph $G$, allowing loops and parallel edges, in a closed surface $N$. Write $H_1(-;\mathbb{F}_2)$ for first homology with coefficients in the field of two elements. On $H_1(N;\mathbb{F}_2)$ the intersection pairing $I_N$ counts transverse intersections modulo two after placing the representing curves in general position. In particular, the self-pairing of a circuit image uses two slightly perturbed copies of that image, not crossings of the unperturbed image with itself.

The embedding $e$ is a parity embedding if and only if for each circuit $c$ in $G$,

$$
I_N(e_*[c],e_*[c])=\lvert E(c)\rvert\pmod 2,
$$

where $[c]\in H_1(G;\mathbb{F}_2)$ is its class and $e_*$ is the induced homology map.

## Depends on

- [Parity embedding on a closed surface](parity-embedding-on-a-closed-surface.md).
- [Binary cycle space](../../../../../GraphTheory/algebraic-graph-theory/graph-homomorphisms-and-homomorphism-counts/cycle-continuous-maps/cycle-space.md), for the graph cycles representing the classes.
- [Singular homology as a functor](../../../../../Topology/algebraic-topology/homology-cohomology/singular-homology-functor.md).

## Proof depends on

- [Local orientation of a manifold at a point](../../../../../Topology/algebraic-topology/orientation-duality/local-orientation.md).

## Expansion

Separate the construction and homological invariance of the mod-two intersection pairing from the local calculation that a perturbed self-pairing is one precisely for an orientation-reversing circuit. Use the latter for the equivalence, without identifying a circuit with an arbitrary binary cycle.

## Sources

- G. Cairns and Y. Nikolayevsky, [*Generalized Thrackle Drawings of Non-bipartite Graphs*](https://doi.org/10.1007/s00454-008-9095-5), *Discrete & Computational Geometry* 41 (2009), 119–134, §2, pp. 121–122 (intersection pairing and pullback), Lemma 1 and Remark 2 (self-pairing and orientation transport).
