# Every tiling by the three polygons is a grid of wheels that encodes a Wang tiling

Whenever the wheel, the staple and the shuriken tile the plane, the wheels form a square grid whose shared sides carry
matching glues, so the Wang tiles tile the plane.

**Lemma (Demaine and Langerman).** Let $T$ be a finite collection of [signed free Wang tiles](signed-free-wang-tiles.md)
and consider a tiling of the plane by copies of the [wheel, the staple and the shuriken](wheel-staple-and-shuriken.md) of
$T$, reflections allowed or not. Then the centres of the $4n$-gons underlying the wheels of the tiling form a square
lattice, every wheel shares an adorned side with each of the four wheels at the nearest points of the lattice, shurikens
and staples fill the rest of the plane, and, after a reflection of the whole tiling when its wheels are reflected, the
glues on the shared sides are those of a tiling of the plane by rotated copies of tiles of $T$. In particular, $T$ tiles
the plane by rotated copies.

## Depends on

- [Signed free Wang tiles](signed-free-wang-tiles.md)
- [The wheel, the staple and the shuriken built from signed free Wang tiles](wheel-staple-and-shuriken.md)
- [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md)
- [Two coded sides of wheels fit exactly when their glues match](coded-wheel-sides-fit-exactly-when-glues-match.md), for adorned sides

## Proof depends on

- [Sums of the angles of the three-polygon construction](angle-sums-in-the-three-polygon-construction.md), to determine how the corners of the wheels are filled
- [Staples alone, and staples with shurikens, do not tile the plane](staples-and-shurikens-do-not-tile-the-plane.md), for the existence of a wheel
- [Two coded sides of wheels fit exactly when their glues match](coded-wheel-sides-fit-exactly-when-glues-match.md), for the glues on shared sides

## Expansion

A good expansion links a page, from a source that proves it, stating that, in a tiling of the plane by copies of
finitely many polygons, at every point on the boundary of a tile the interior angles of the tiles having a vertex there,
together with $\pi$ for each tile having the point inside one of its edges, add up to $2\pi$; and a page, from a source
that gives it, for how the sides of a wheel meet the sides of shurikens and of other wheels, with the small gaps that
staples fill, which rests on the edge lengths of the notches and of the staple.

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): Lemma 3.5 with its proof and footnote 3 (Section 3.4, pp. 39:8–39:9).
