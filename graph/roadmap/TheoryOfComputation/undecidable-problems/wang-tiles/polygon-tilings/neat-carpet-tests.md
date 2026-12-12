# Neat carpets and extension of polygon patches

A carpet is *anchored* when one chosen tile is placed with its center of gravity at the origin and with a fixed canonical rotation. It is *neat within radius* $r$ if each vertex at Euclidean distance less than $r$ from the origin is either interior with total incident angle $2\pi$, or on the boundary with contiguous incident angles totaling $\pi$.

For a computable radius $r>0$, the plane-tiling test asks whether there is an anchored carpet neat within that radius. In the completion test, one anchors a tile of the prescribed patch $P$ and tests extensions containing $P$, not arbitrary carpets. Lemma 4.8 gives the local test for a seamless patch: its combinatorial gluing and the position of its first tile determine all tile positions. The paper makes a prescribed patch seamless by adding a shared vertex along each seam without changing the tile shapes.

The steps to expand are the local angle and edge-length equality tests, their co-RE composition, and the passage from anchored carpets neat at arbitrarily large radii to a plane tiling, retaining $P$ in the completion case (Lemma 4.12).

## Depends on

- [Carpets and patches of polygonal tiles](polygon-patches.md)
- [Machine representation of a computable real number](computable-real-input.md)
- [Co-recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Equality of computable real numbers](computable-real-equality.md)
- [Finite disjunctions and enumerable conjunctions of co-RE problems](co-re-closure.md)

## Sources

- Erik D. Demaine and Stefan Langerman, [“Tiling with Three Polygons Is Undecidable”](https://doi.org/10.4230/LIPIcs.SoCG.2025.39), *SoCG 2025*, LIPIcs 332, article 39, §4.2, Lemmas 4.4–4.10, the Extension Theorem 4.11 and Lemma 4.12, pp. 39:12–15.
