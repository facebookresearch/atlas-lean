# A rhombus tiling exists exactly when every disk test succeeds

Let $X$ be an edge-to-edge rhombus subshift specified by forbidden patterns $F$ on a fixed finite shapeset. For a finite colored tileset $T$ on those shapes, there exists a matching $T$-tiling whose color-erasure lies in $X$ if and only if the rank-$n$ disk test for $F,T$ succeeds for every $n\in\mathbb N$.

## Depends on

- [The domino problem on a rhombus subshift](domino-problem-on-a-rhombus-subshift.md)
- [The finite disk test for a rhombus tiling](finite-disk-test-for-rhombus-tilings.md)

## Proof depends on

- [Compactness of rhombus tiling spaces](compactness-of-rhombus-tiling-spaces.md)
- [Passing from centered finite patches to a whole-plane tiling](local-limit-of-centered-rhombus-patches.md)

## Expansion

The forward direction takes patches of a tiling. For the reverse direction, center each finite witness at its disk vertex. The finite-patch limit step supplies a subsequence converging locally to a matching whole-plane tiling; the witnesses need not be nested or individually extendable. For each fixed forbidden pattern, all sufficiently late patches avoid it, so it cannot occur in the limit.

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and C. Noûs, [“The Domino Problem Is Undecidable on Every Rhombus Subshift”](https://doi.org/10.1007/978-3-031-33264-7_9), DLT 2023, LNCS 13911, pp. 100–112; §3.1, compactness equivalence in the proof of Proposition 16, and §3.3, Remark 29 of [arXiv:2302.12086v1](https://arxiv.org/abs/2302.12086v1).
