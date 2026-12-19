# Passing from centered finite patches to a whole-plane tiling

Justify the local limit used in the reverse direction of the disk criterion. Fix a finite rhombus shapeset, a sequence $F$ of forbidden geometric patterns, and a finite colored tileset $T$. For each positive integer $n$, take a matching rank-$n$ witness: a finite patch of $T$-tiles of minimal radius $n$ whose color-erasure avoids the first $n$ patterns of $F$. Translate the vertex at the center of its radius-$n$ disk to the origin.

The required step is to extract a subsequence converging locally on bounded disks to a matching $T$-tiling of the whole plane. The given patches need not be nested, and none is assumed to extend to a whole tiling.

## Depends on

- [The finite disk test for a rhombus tiling](finite-disk-test-for-rhombus-tilings.md)
- [The domino problem on a rhombus subshift](domino-problem-on-a-rhombus-subshift.md)

## Proof depends on

None.

## Expansion

Account for the passage from finite local patterns around the chosen vertices to a single limit on all bounded disks. The compact spaces of whole tilings and the centered finite patches are different objects. In the proof of Proposition 16, avoidance of every fixed forbidden pattern is then checked in the limit, since all sufficiently late patches avoid it.

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and C. Noûs, [“The Domino Problem Is Undecidable on Every Rhombus Subshift”](https://doi.org/10.1007/978-3-031-33264-7_9), DLT 2023, LNCS 13911, pp. 100–112; §§2.1–2.2 on locally versus globally allowed patches, and §3.1, the subsequence of finite patches in the proof of Proposition 16 of [arXiv:2302.12086v1](https://arxiv.org/abs/2302.12086v1).
