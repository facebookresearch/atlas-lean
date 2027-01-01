# Signed free Wang tiles

Signed free Wang tiles are unit squares whose edges carry glues with a sign and a value; the squares may be rotated, and
possibly reflected, and two glues fit together when their values agree and their signs differ.

A classical [Wang tile](../wang-tiles-and-valid-tilings.md) is *unsigned* and *translation-only*: it is a unit square with
a glue (a color) on each of its four sides (north, east, south, west), copies of it are only translated, and two adjacent
edges match if their glues are equal.

A *signed glue* is a pair $(\sigma, g)$ of a sign $\sigma \in \{+, -\}$ and a value $g$; two signed glues $(\sigma, g)$ and
$(\sigma', g')$ *match* if $\sigma \neq \sigma'$ and $g = g'$. A *signed free Wang tile* is a unit square with a signed glue
on each edge, whose copies may be rotated and, in the variant that allows reflections, reflected. A *tiling of the plane*
by a finite collection $T'$ of signed free Wang tiles places on each unit square $[i, i+1] \times [j, j+1]$ with
$(i, j) \in \mathbb{Z}^2$ the image of a tile of $T'$ under a symmetry of the square (a rotation by a multiple of a right
angle or, when reflections are allowed, also a reflection), so that on every edge shared by two squares the two glues
match. Two tilings of the plane are *equal up to a global isometry* if an isometry of the plane maps one onto the other.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): Section 2, unsigned translation-only and signed free Wang tiles (p. 39:3) and Figure 1 (p. 39:4). The source describes tilings by signed free Wang tiles in words; the grid formulation above is this page's.
