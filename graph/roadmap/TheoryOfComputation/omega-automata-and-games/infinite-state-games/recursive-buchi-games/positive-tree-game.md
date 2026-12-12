# A Büchi game for the existence of a branch

Let $S$ be a rooted recursive tree, with edges directed from parent to child. Adjoin a vertex $g$ and an edge to $g$ from every vertex, including $g$ itself. Subdivide each edge once, including the loop at $g$, by inserting a distinct intermediate vertex. Make the root of $S$ initial. Player 0 owns the vertices of $S$ and $g$; player 1 owns precisely the intermediate vertices. The Büchi set consists of the vertices of $S$, not $g$ or any intermediate vertex.

Player 0 has a winning strategy in this recursive Büchi game if and only if $S$ has an infinite branch.

## Proof sketch

At each intermediate vertex there is only one move. Following a branch therefore visits tree vertices infinitely often. Once play takes an edge towards $g$, it can only traverse the subdivided loop, neither of whose vertices belongs to the Büchi set. To win, player 0 must keep choosing children forever.

## Depends on

- [Branches of recursive trees](recursive-tree-branches.md)
- [The recursive Büchi winner problem](recursive-buchi-winner.md)

## Proof depends on

None.

## Sources

- M. Hutagalung, N. Hundeshagen, D. Kuske, M. Lange and É. Lozes, [“Multi-Buffer Simulations for Trace Language Inclusion”](https://doi.org/10.4204/EPTCS.226.15), *EPTCS* **226** (2016), §4, proof of Theorem 6, p. 218 (the game $G_i$ for $S_i$).
