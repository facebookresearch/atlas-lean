# Tiling the plane with computable polygons is in co-RE

For finitely many computable polygons, failure to tile the plane, and failure of a given patch to extend to a tiling, can
be confirmed by an algorithm in finite time.

**Theorem (Demaine and Langerman).** Let $T$ be a finite set of
[computable polygons](polygon-tilings-and-computable-polygons.md); reflections of the tiles may be allowed or forbidden.

1. Deciding whether $T$ tiles the plane is in co-RE: some algorithm, given $T$, halts exactly when $T$ fails to tile the
   plane.
2. Deciding, for a given patch $P$ of tiles from $T$, whether $P$ [can be completed](polygon-tilings-and-computable-polygons.md)
   by copies of the polygons of $T$ is in co-RE.

This applies in particular to polygons whose side lengths and degree measures of angles are radical expressions, since
such numbers are computable.

## Remarks

The source's claims beyond the statement above. Its introduction states the result for a given, possibly empty, connected
set of placed tiles (Theorem 1.5, p. 39:3). It notes that testing a computable number for zero is itself
co-RE-complete, and that even a single computable pentagon makes tiling
[co-RE-hard](one-computable-pentagon-tiling-is-co-re-hard.md) (Section 4.1, p. 39:11).

## Depends on

- [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md)

## Proof depends on

None.

## Expansion

A good expansion links pages for the carpets and neat carpets of Section 4.2, for Lemma 4.4 (a finite
disjunction, or a recursively enumerable conjunction, of co-RE problems is again in co-RE), for Lemma 4.8 (whether an
anchored carpet neat within a given computable radius exists is a co-RE question, and if none exists there is no tiling),
for Lemma 4.12 (neat carpets of every radius give a tiling of the plane) and for the closure of computable numbers under the arithmetic operations, roots and the
trigonometric functions (Theorem 4.2, cited from Brattka, Hertling and Weihrauch).

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): Theorem 4.13 and its proof (Section 4.2, p. 39:15), with Theorem 1.5 (p. 39:3), the abstract (p. 39:1), Theorem 4.2 and the closing remark of Section 4.1 on computable numbers (pp. 39:10–39:11), and the lemmas of Section 4.2 (pp. 39:12–39:15); the proofs omitted there read in the full version, arXiv:2409.11582v1, Section 4.
