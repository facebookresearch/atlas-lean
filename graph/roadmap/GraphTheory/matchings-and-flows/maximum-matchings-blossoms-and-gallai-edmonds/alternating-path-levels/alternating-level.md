# Even and odd levels of a vertex

For a subgraph $M$ of a simple graph $G$, the chosen level of $v$ is the shortest length of a
simple alternating path of the specified parity from a vertex outside $V(M)$ to $v$, or
infinity if there is no such path. For a matching, vertices outside $V(M)$ are precisely those
incident to no matched edge. The parity flag is false for even and true for odd.

## Sources

- V. V. Vazirani, *A Proof of the MV Matching Algorithm*, [§3, Definition 3.2, pp. 8–9](https://arxiv.org/pdf/2012.03582v1#page=8).
