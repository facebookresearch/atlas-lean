# Existence of a neat anchored carpet for a computable radius is a co-RE question

For finitely many computable polygons, whether some anchored carpet is neat within a given computable radius is a co-RE question, and without such a carpet the polygons cannot tile the plane; the same holds for carpets containing a given patch.

Let $\mathcal T$ be a finite set of computable polygons and $r>0$ a computable number, with [carpets, anchored carpets and neatness](carpets-and-neat-carpets.md) defined on that page and problems [in co-RE](polygon-tilings-and-computable-polygons.md) as on that page.

1. The problem that asks, for $\mathcal T$ and $r$, whether an anchored carpet over $\mathcal T$ that is neat within radius $< r$ exists is co-RE; and when none exists, $\mathcal T$ cannot tile the plane.
2. The problem that asks, for $\mathcal T$, a seamless patch $P$ of tiles from $\mathcal T$ and $r$, whether some carpet containing $P$ is neat within radius $< r$ is co-RE; and when none exists, $P$ [cannot be completed](polygon-tilings-and-computable-polygons.md).

## Depends on

- [Carpets, seamless carpets and neat carpets of polygon tiles](carpets-and-neat-carpets.md)
- [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md)

## Proof depends on

- [Co-RE is closed under finite disjunction and recursively enumerable conjunction](co-re-closed-under-disjunction-and-re-conjunction.md)
- [Arithmetic and elementary functions of computable real numbers are computable](computable-reals-closed-under-elementary-operations.md), for a computable bound on $N(r)$

## Expansion

A good expansion adds pages for Lemma 4.5 of the source (whether given gluing data of a candidate seamless carpet describe an actual seamless carpet is a co-RE-complete question); for Lemma 4.6 (for a computable $r>0$ and an anchored carpet, whether neatness within radius $< r$ holds for the carpet is a co-RE question); for Lemma 4.7 (if $\mathcal T$ tiles the plane, then for every $r>0$ some anchored seamless patch of at most $N(r)$ tiles is neat within radius $< r$, and when $P$, a seamless patch, can be completed, some such patch contains $P$ and has at most $|P|+N(r)$ tiles, where $N(r)\le\pi(r+2\rho)^2/A_{\min}$); and for the fact that the combinatorial gluings with a bounded number of tiles are finitely many and can be listed by an algorithm.

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): Lemma 4.8 (Section 4.2, p. 39:14), with Lemmas 4.5–4.7 and the proof of Lemma 4.7 (pp. 39:13–39:14); the proof of Lemma 4.8 read in the full version, arXiv:2409.11582v1, Lemma 4.7.
