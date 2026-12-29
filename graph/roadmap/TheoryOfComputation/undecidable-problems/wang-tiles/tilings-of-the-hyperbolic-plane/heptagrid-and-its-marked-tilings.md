# The heptagrid and its tilings by marked heptagons

The heptagrid is the tessellation of the hyperbolic plane by regular heptagons meeting three at each vertex; a tiling problem on it places copies of finitely many heptagonal prototiles with marked sides on its cells so that tiles sharing a side carry matching marks.

The *heptagrid* is the regular tessellation $\{7, 3\}$ of the hyperbolic plane, by copies of the regular heptagon with interior angles $2\pi/3$, obtained from one such heptagon by repeated reflection in the sides. Its *cells* are these heptagons, and two cells are *adjacent* when they share a side. A *prototile* is a heptagon of the heptagrid each of whose seven sides carries a mark taken from a finite set, and a *copy* of a prototile is its image, marks included, under an isometry of the hyperbolic plane that maps the heptagrid onto itself. For a finite set $S$ of prototiles, a *tiling of the heptagrid by $S$* puts on every cell a copy of one of the prototiles of $S$, so that any two tiles sharing a side carry the same mark on it, as for [Wang tiles](../wang-tiles-and-valid-tilings.md) in the Euclidean plane.

For the domino problem the source admits only some copies, defined through rows of cells called *isoclines*. In the tilings it builds from four basic prototiles by its rules (R0), every sector of the heptagrid is spanned by a tree of tiles, a *level* of such a tree being the set of its tiles at a given distance from its root, and the levels continue one another into bi-infinite curves, the isoclines. On each tile the isocline through it is drawn as the tile's *level mark*: a segment $w$ joining the mid-points of sides 2 and 7, or a segment $b$ joining those of sides 2 and 6 or of sides 3 and 7, in the source's numbering of the sides. Every fourth isocline is colored, alternately green and orange, a green one counting as higher than an orange one, which fixes the directions up and down; the isoclines also fix the directions left and right. A copy of a prototile is admitted exactly when its isometry places the tile from an isocline onto an isocline so that the directions left, right, up and down at its old place agree with those at its new place. The source also phrases the condition through the level marks: an isometry is admitted exactly when it takes every tile carrying the mark $w$ (respectively $b$) on an isocline to a tile carrying the same mark on an isocline, possibly a different one; the source notes that this rules out rotations, which the shifts leaving the heptagrid invariant would otherwise generate.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [The hyperboloid model of hyperbolic `n`-space](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/hyperboloid-model/hyperboloid.md)

## Proof depends on

None.

## Expansion

A good expansion states the trees of the heptagrid with the rules (R0) and the side numbering of Table (N) (Section 2.2), their levels with Proposition 1, and the isoclines with their level marks (Lemma 1, Sections 2.2.1 and 2.3, Lemma 6). It also settles which tiling by the rules (R0) the isoclines refer to (p. 13), which isocline is the first colored one (p. 25), what a prototile of an arbitrary finite set carries for the convention, or else a reference structure of isoclines fixed in advance, and which of the two formulations of the admitted copies is meant (pp. 25 and 34).

## Sources

- M. Margenstern, "The domino problem of the hyperbolic plane is undecidable: new proof", *Complex Systems* 32(1):19–56, 2023, doi:[10.25088/complexsystems.32.1.19](https://doi.org/10.25088/complexsystems.32.1.19); read in arXiv:2205.07317v2 ([arXiv](https://arxiv.org/abs/2205.07317v2)), whose numbering is used: the heptagrid and its sectors (Section 2.1, pp. 3–5), trees of the heptagrid and their levels (Section 2.2, pp. 5–6), the level marks $w$ and $b$ (Section 2.2.1, p. 13), the continuation of levels (Lemma 1, p. 11), isoclines and their marks (Section 2.3, Lemma 6, pp. 17–18), the colors of the isoclines and the copies admitted (Section 2.6, p. 25), and the placement convention of the tiling problem (Section 3.3, p. 34). The source states both formulations of the admitted copies (Section 2.6, p. 25, and Section 3.3, p. 34) and does not compare them.
