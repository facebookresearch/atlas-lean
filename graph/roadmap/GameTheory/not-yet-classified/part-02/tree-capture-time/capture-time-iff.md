# Optimal one-cop capture time on a tree

Let $G$ be a finite undirected tree of positive diameter $D$, measured in edges. For a
nonnegative integer $t$, one cop can choose an opening before the robber is placed and force
capture by round $t$ against every legal play exactly when $\lceil D/2\rceil\le t$. Round
zero consists only of placement; in each later round the cop moves first, and each token may
stay or move to an adjacent vertex. Capture is immediate when the tokens coincide.

## Sources

- Abbas Mehrabian, [*The capture time of grids*](https://arxiv.org/pdf/1008.4424v2), arXiv:1008.4424v2, 31 October 2010, §2, Theorem 1, one cop on a tree, not the grid result.
