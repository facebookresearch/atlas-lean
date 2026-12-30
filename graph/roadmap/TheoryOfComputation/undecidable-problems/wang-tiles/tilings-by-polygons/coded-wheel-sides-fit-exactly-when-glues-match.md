# Two coded sides of wheels fit exactly when their glues match

Two copies of a wheel can be fitted together along coded sides exactly when the glues written there have equal values
and different signs, and a reflected copy fits no unreflected one.

Consider the [wheel](wheel-staple-and-shuriken.md) of a finite collection of signed free Wang tiles. The *adorned side* of a
copy of the wheel, for one of the sides of the underlying $4n$-gon, is the part of the boundary of the copy between the two
corners bounding that side. Two adorned sides of copies with disjoint interiors *fit* if they coincide as sets.

**Lemma (Demaine and Langerman).**

1. Two copies of the wheel, both unreflected or both reflected, can be placed so that a given adorned side of the first
   fits a given adorned side of the second if and only if the glues carried by these sides have equal values and
   different signs.
2. An adorned side of a reflected copy of the wheel fits no adorned side of an unreflected copy.

## Depends on

- [The wheel, the staple and the shuriken built from signed free Wang tiles](wheel-staple-and-shuriken.md)
- [Signed free Wang tiles](signed-free-wang-tiles.md), for matching glues
- [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md), for copies and reflected copies

## Proof depends on

None.

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): Section 3.1 with Figure 4, on matching glues between wheels and on reflected wheels (pp. 39:5–39:6).
