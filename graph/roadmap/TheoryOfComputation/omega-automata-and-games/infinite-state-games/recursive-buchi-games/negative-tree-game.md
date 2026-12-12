# A Büchi game for the absence of a branch

Let $T$ be a rooted recursive tree, with edges directed from parent to child. Adjoin a vertex $h$ and an edge to $h$ from every vertex, including $h$ itself. Subdivide every edge once by a distinct intermediate vertex. Start at the root of $T$. Player 0 owns exactly the intermediate vertices; player 1 owns the tree vertices and $h$. The Büchi set consists of $h$ and the intermediate vertex on the loop from $h$ back to itself.

Player 0 has a winning strategy in this recursive Büchi game if and only if $T$ has no infinite branch.

## Proof sketch

Player 0's intermediate moves are forced. Player 1 can avoid $h$ forever exactly by following an infinite branch. Otherwise play reaches $h$, and thereafter alternates between the two Büchi vertices forever.

## Depends on

- [Branches of recursive trees](recursive-tree-branches.md)
- [The recursive Büchi winner problem](recursive-buchi-winner.md)

## Proof depends on

None.

## Sources

- M. Hutagalung, N. Hundeshagen, D. Kuske, M. Lange and É. Lozes, [“Multi-Buffer Simulations for Trace Language Inclusion”](https://doi.org/10.4204/EPTCS.226.15), *EPTCS* **226** (2016), §4, proof of Theorem 6, p. 218 (the game $H_i$ for $T_i$ and its closed two-vertex Büchi cycle).
