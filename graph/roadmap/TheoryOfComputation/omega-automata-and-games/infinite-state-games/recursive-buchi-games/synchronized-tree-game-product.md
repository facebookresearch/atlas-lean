# The synchronized product tests for a branch in one tree and none in the other

Let $S$ and $T$ be rooted recursive trees. Let $G=G_0(S)$. Form $H$ from $G_1(T)$ by inserting a fresh nonaccepting player-0 start vertex with the original root as its sole successor. This forced first move preserves the winner of the second game and makes the starts of $G$ and $H$ belong to the same player. Both arenas still alternate owners along every edge.

In the synchronized product, a vertex is a pair $(g,h)$ of vertices of $G$ and $H$ with the same owner. That player owns the pair and chooses one successor in each coordinate: an edge to $(g',h')$ exists exactly when $g\to g'$ is an edge of $G$ and $h\to h'$ is an edge of $H$. The start is the pair of starts and a pair is accepting exactly when both coordinates are accepting. This is a recursive Büchi game. Player 0 has a winning strategy from its start if and only if $S$ has an infinite branch and $T$ has no infinite branch.

## Depends on

- [Alternating Büchi games from recursive trees](alternating-games-from-recursive-trees.md)

## Proof depends on

- [Infinite branches determine the winners of the tree games](winners-of-recursive-tree-games.md)

## Expansion

Membership, ownership, acceptance, and edges are decidable by the component tests. Both coordinates always have a successor, and both successors have the opposite owner from their predecessors, so a pair of successors is again a product vertex. Every play is infinite and projects to legal plays in the two components.

In $H$, reaching either accepting vertex commits the play to the accepting cycle. Consequently, if both projections satisfy their Büchi conditions, the $H$ projection is accepting at all sufficiently late steps and the $G$ projection is accepting infinitely often. The product therefore visits accepting pairs infinitely often. Conversely, infinitely many accepting pairs give infinitely many accepting vertices in each projection.

If $S$ has an infinite branch and $T$ has none, player 0 can use the winning strategy of each component in its respective coordinate, since the same player moves in both. If $S$ has no infinite branch, player 1 can instead enforce a losing $G$ projection for player 0. If $T$ has an infinite branch, player 1 can enforce a losing $H$ projection for player 0. In either case player 1 can select any legal successor in the other coordinate, so the product is losing for player 0.

## Sources

- M. Hutagalung, N. Hundeshagen, D. Kuske, M. Lange and É. Lozes, [Multi-Buffer Simulations for Trace Language Inclusion](https://arxiv.org/html/1609.04098v1), GandALF 2016, *Electronic Proceedings in Theoretical Computer Science* 226, §4, proof of Theorem 6, the direct product of the two tree games. The forced initial move makes the starting phases of the two arenas explicit.
