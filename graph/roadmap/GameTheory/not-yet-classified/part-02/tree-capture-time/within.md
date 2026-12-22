# Capture within a round budget

On a simple undirected graph, let $c,r$ be the cop and robber vertices, and $t$ a nonnegative
integer budget. Coincident tokens are captured immediately, even with no rounds left. In a
new round the cop stays or moves along one edge, seeing the current robber vertex. Unless
that move captures, the robber then stays or moves along one edge. A winning cop choice must
succeed against every such reply, including a reply onto the cop.

## Sources

- Abbas Mehrabian, [*The capture time of grids*](https://arxiv.org/pdf/1008.4424v2), arXiv:1008.4424v2, 31 October 2010, §1, initial placement and the cop-first rules.
