# Transferring pebbles to a star in the weak bijective game

Let $k\ge3$ be an integer. Take the two colored parity companions of the complete
graph $K_k$, with even subsets at every vertex in the first companion and odd
subsets only at the distinguished vertex in the second.

Player I wins the weak bijective $k$-pebble game from the empty position when the
local test also requires matching colors. I can do so in at most $2k-1$ rounds,
choosing nodes in the first companion. The final test, if reached, uses its
empty-subset node at the distinguished vertex and the $k-1$ nodes $e^0$, one
for each edge $e$ incident to that vertex.

## Depends on

- [The two parity companions of a multigraph](../cfi-companions.md)
- [Weak bijective $k$-pebble equivalence](../weak-bijective-game.md)

## Proof depends on

- [Weak bijective $k$-pebble equivalence](../weak-bijective-game.md): an edge node can be tested against the vertex node it replaces.

## Expansion

Check that inconsistent choices on an edge away from the distinguished vertex
can be exposed in one more round. Otherwise transfer the pebbles one at a time,
checking parity on the remaining star before dropping any of its nodes.

## Sources

For the separation, see M. Grohe and M. Otto, *Pebble Games and Linear Equations*,
arXiv:1204.1990v3, §5.2, Theorem 5.17(1).
