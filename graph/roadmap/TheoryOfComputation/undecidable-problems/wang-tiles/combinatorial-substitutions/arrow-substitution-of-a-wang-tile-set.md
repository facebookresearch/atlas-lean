# The arrow substitution of a Wang tile set is consistent exactly when the set tiles no cycle

From a finite set of Wang tiles one builds a two-dimensional domino-to-domino substitution whose rules place each tile immediately to the left of the tile its arrow points at; this substitution is consistent if and only if the tile set admits no valid tiling of a cycle.

Let $T$ be a finite set of [Wang tiles](../wang-tiles-and-valid-tilings.md), a tile $a$ having the colors $a_N, a_E, a_S, a_W$ on its north, east, south and west edges. Tiles $a, b \in T$ *match at offset* $u \in \{\pm(1, 0), \pm(0, 1)\}$ when their colors agree on the edge that $a$ placed at the origin shares with $b$ placed at $u$: $a_E = b_W$ for $u = (1, 0)$, $a_N = b_S$ for $u = (0, 1)$, $a_W = b_E$ for $u = (-1, 0)$ and $a_S = b_N$ for $u = (0, -1)$. A *valid tiling of a cycle* by $T$ is a sequence $(p_1, a_1), \dots, (p_n, a_n)$ of positions $p_i \in \mathbb{Z}^2$ and tiles $a_i \in T$ with $n \ge 5$, $(p_n, a_n) = (p_1, a_1)$ and $p_1, \dots, p_{n-1}$ pairwise distinct, such that for every $1 \le i \le n - 1$ the step $p_{i+1} - p_i$ lies in $\{\pm(1, 0), \pm(0, 1)\}$ and $a_i$ and $a_{i+1}$ match at offset $p_{i+1} - p_i$. Tiles of the cycle that are adjacent in the plane but not consecutive in the sequence need not match.

Each arrow $\delta$ stands for a unit vector $e(\delta)$: $e(\rightarrow) = (1, 0)$, $e(\uparrow) = (0, 1)$, $e(\leftarrow) = (-1, 0)$ and $e(\downarrow) = (0, -1)$. The *arrow substitution* $\sigma_T$ is the two-dimensional [combinatorial substitution](combinatorial-substitutions-and-consistency.md) on the alphabet $T \times \{\rightarrow, \uparrow, \leftarrow, \downarrow\}$ whose base patterns are single cells, $\sigma_{\mathrm{base}}(t) = \{[(0, 0), t]\}$ for every type $t$, and whose concatenation rules are, for each $u \in \{(1, 0), (0, 1)\}$, all tiles $a, b \in T$ that match at offset $u$ and all arrows $\delta, \delta'$:

- $((a, \delta), (b, \delta'), u) \mapsto (1, 0)$ when $e(\delta) = u$ and $e(\delta') \ne -u$;
- $((a, \delta), (b, \delta'), u) \mapsto (-1, 0)$ when $e(\delta') = -u$ and $e(\delta) \ne u$.

There are no other rules. So the starting patterns of $\sigma_T$ are the dominoes of matching tiles in which exactly one tile's arrow points at the other tile, and the rule of such a domino places the image of the pointing tile immediately to the left of the image of the pointed tile.

**Lemma.** For every finite set $T$ of Wang tiles, $\sigma_T$ is a domino-to-domino substitution, and $\sigma_T$ is consistent if and only if $T$ admits no valid tiling of a cycle.

## Depends on

- [Combinatorial substitutions, consistency and overlapping](combinatorial-substitutions-and-consistency.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)

## Proof depends on

- [Consistency of a substitution on a pattern is characterized by loops](consistency-on-a-pattern-by-loops.md)

## Sources

- T. Jolivet and J. Kari, "Consistency of multidimensional combinatorial substitutions", *Theoretical Computer Science* 454:178–188, 2012, doi:[10.1016/j.tcs.2012.03.050](https://doi.org/10.1016/j.tcs.2012.03.050); read in arXiv:1112.1841v2 ([arXiv](https://arxiv.org/abs/1112.1841v2)), whose numbering is used: valid tilings of cycles (Section 3, p. 6), the substitution of the proof of Theorem 3.1 with the twelve rule schemes drawn there and the equivalence between its consistency and the absence of a valid tiling of a cycle (Section 3.1, pp. 6–7), and its being domino-to-domino (Remark 3.2, p. 7).
