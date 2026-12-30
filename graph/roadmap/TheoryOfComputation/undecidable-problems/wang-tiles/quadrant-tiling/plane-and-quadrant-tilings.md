# Plane Wang tiling and unseeded quadrant tiling are many-one equivalent

Consider two decision problems: whether a finite set of Wang tiles tiles $\mathbb Z^2$ with matching edge colours, and whether a finite set of types with allowed horizontal and vertical pairs tiles $\mathbb N^2$. Neither problem prescribes a tile at the origin or requires a tile to recur.

The following maps are computable, and in each direction the input admits a tiling if and only if the output does.

- **Plane to quadrant.** For a Wang set $S$, take the same tiles as types. Allow $(s,t)\in S^2$ horizontally exactly when the east colour of $s$ equals the west colour of $t$, and vertically exactly when the north colour of $s$ equals the south colour of $t$.
- **Quadrant to plane.** For a type set $T$ with horizontal relation $H$ and vertical relation $V$, use $T$ as the colour set. Take precisely the Wang tiles with west and south colour $a$, east colour $b$ and north colour $c$ for triples $(a,b,c)\in T^3$ with $(a,b)\in H$ and $(a,c)\in V$.

Encode a Wang set as a list of distinct quadruples of natural numbers in north, east, south, west order. Encode a quadrant instance with $k$ types by $k$ and two Boolean $k\times k$ tables. The first map numbers types by list position starting at zero; the second lists tiles in lexicographic order of the triples. Use primitive recursive tuple and list codes, with malformed codes counted as no-instances and sent to the empty tile set. Empty tile sets are allowed and admit no tiling.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md): fixed orientations and matching on the integer plane.
- [The quadrant tiling problem](quadrant-tiling-problem.md): the two adjacency relations on the nonnegative lattice.
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md): the machine characterization of many-one reducibility.

## Proof depends on

- [Restriction of a plane tiling](../restrict.md): validity on the nonnegative lattice.
- [Compactness criterion for Wang tilings](../exists-valid-iff-squares.md): equivalence of plane tilability and tilability of all centred squares.

## Expansion

The component results are computability of the two finite maps, equivalence of plane and quadrant tilability for a fixed Wang set, and the correspondence between solutions of the two relations and quadrant tilings by the tiles indexed by triples.

## Sources

The many-one equivalence is derived here. The following credits are for the definitions only.

For Wang tiles and valid tilings:

- J. Kari, "Theory of cellular automata: a survey", *Theoretical Computer Science* 334(1–3):3–33, 2005: Section 2.8 (Wang tiles, valid tilings, periodic and aperiodic tile sets, NW-deterministic tile sets, and the compactness remark).

For the quadrant instance and its solutions:

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §6.2, Definition 26 (p. 750).
