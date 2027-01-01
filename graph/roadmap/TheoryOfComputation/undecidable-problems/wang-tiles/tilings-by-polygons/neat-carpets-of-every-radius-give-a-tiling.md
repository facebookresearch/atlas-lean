# Anchored carpets neat within every radius give a tiling of the plane

If a finite set of polygons has, for arbitrarily large radii, anchored carpets neat within them, then it tiles the plane; likewise, a patch contained in such carpets can be completed to a tiling.

Let $\mathcal T$ be a finite set of prototiles, with [carpets, anchored carpets and neatness](carpets-and-neat-carpets.md) defined on that page.

1. If for arbitrarily large $r$ some anchored carpet over $\mathcal T$ is neat within radius $< r$, then $\mathcal T$ tiles the plane.
2. If $P$ is an anchored patch of tiles from $\mathcal T$ and, for arbitrarily large $r$, some carpet containing $P$ is neat within radius $< r$, then $P$ [can be completed](polygon-tilings-and-computable-polygons.md).

## Depends on

- [Carpets, seamless carpets and neat carpets of polygon tiles](carpets-and-neat-carpets.md)
- [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md)

## Proof depends on

None.

## Expansion

A good expansion adds pages for Lemma 4.10 of the source (for an anchored carpet $C$ neat within radius $< r+2\rho$, some patch covers $D_{r/2}$ and contains every tile of $C$ that meets $D_{r/2}$), and for the Extension Theorem (Theorem 4.11 of the source, which credits its first part to Grünbaum and Shephard and says in its footnote 4 that their proof also gives the second): finitely many prototiles that tile disks of every radius tile the plane, and a patch contained in patches that cover disks of every radius centered in it can be completed.

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): Lemma 4.12 (Section 4.2, p. 39:15), with Lemma 4.10 and its proof (pp. 39:14–39:15) and Theorem 4.11 (p. 39:15); the proof of Lemma 4.12 read in the full version, arXiv:2409.11582v1, Lemma 4.11.
- B. Grünbaum and G. C. Shephard, *Tilings and Patterns*, W. H. Freeman, 1987, p. 151 (not read; unverified).
