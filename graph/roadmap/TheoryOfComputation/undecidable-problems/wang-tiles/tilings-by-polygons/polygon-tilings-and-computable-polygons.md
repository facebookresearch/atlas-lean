# Polygon tilings and computable polygons

Finitely many polygons tile the plane, or a subset of it, when congruent copies of them cover it without overlapping; the
polygons can be given exactly or only through programs that approximate their angles and edge lengths.

A *prototile* is a [simple polygon](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md),
and a *tile* is the image of a prototile under an isometry of the plane. Two variants are considered: either every
isometry is allowed, reflections included, or only the orientation-preserving ones (translations and rotations). A finite
set of prototiles *tiles* a set $X \subseteq \mathbb{R}^2$ if some collection of tiles, each a copy of one of the
prototiles, has union $X$ and pairwise disjoint interiors; it *tiles the plane* if it tiles $\mathbb{R}^2$. A set
$X \subseteq \mathbb{R}^2$ is *periodic* if it is invariant under the translations by two linearly independent vectors. A
finite set of placed tiles with pairwise disjoint interiors *can be completed* if some tiling of the plane by the
prototiles contains all of them. Such a set is a *patch* if the union of its tiles is a topological disk. The tiling
problem for [Wang tiles](../wang-tiles-and-valid-tilings.md) is the analogous problem for unit squares that are only
translated and must match colors.

As input, a polygon is given by the sequence of its interior angles and edge lengths in counterclockwise order around its
boundary, the angles measured in degrees. A real
number $a$ is *computable* if a Turing machine $T_a$ outputs, on every positive integer $n$, an integer $T_a(n)$ with

$$
\frac{T_a(n) - 1}{n} \le a \le \frac{T_a(n) + 1}{n} ,
$$

and a *computable polygon* is a polygon, promised to be closed and simple, whose angles and side lengths are computable
numbers, each given by such a machine. A polygon is *nice* if its angles are rational multiples of $\pi$ (rational
numbers of degrees) and its edge lengths are given by radical expressions. A patch is given by a seamless combinatorial gluing: the prototile of each
tile, the tile vertices that coincide and the order in which tile edges overlap, such that these data and the position of
one tile, placed canonically, determine the positions of all tiles. A
periodic set is given, on this page's choice since the source fixes no encoding, by two linearly independent period vectors
and a polygonal region whose translates by the lattice they generate make up the set, the coordinates of the vectors and of
the region's vertices being computable numbers.

A decision problem is *in co-RE* if its set of yes-instances is
[co-recognizable](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md), that is, its
no-instances form a recursively enumerable set: some algorithm halts exactly on the no-instances. It is *co-RE-hard* if every set whose complement is recursively enumerable
[many-one reduces](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md)
to its yes-instances, and *co-RE-complete* if it is both. It is *decidable* if a
[multi-stack machine decides it](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise. A map between such finite
inputs is *computable* if a multi-stack machine computes it on codes, as for
[mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md). For inputs with a promise,
such as computable polygons, the conditions concern the inputs that meet the promise.

## Depends on

- [Simple polygons](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Co-recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [m-complete for the recursively enumerable sets](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): Section 1 (tilings, Problems 1 and 2, periodic subsets, co-RE, pp. 39:1–39:3), Section 3.5 (nice polygons, p. 39:9), Section 4.1 with Definition 4.1 (computable numbers and polygons, p. 39:10), and Section 4.2 (carpets, patches and combinatorial gluings, pp. 39:12–39:13).
