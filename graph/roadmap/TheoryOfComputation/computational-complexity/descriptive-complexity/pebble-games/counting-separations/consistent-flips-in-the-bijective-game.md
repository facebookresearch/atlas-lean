# Consistent flips in the bijective game on complete graph companions

Let $k\ge3$ be an integer. Take the two colored parity companions of the complete
graph $K_k$, with even subsets at every vertex in the first companion and odd
subsets only at the distinguished vertex in the second.

Player II wins the ordinary bijective game with $k-1$ labeled pairs from the empty
board, treating colors as unary relations. More precisely, II can keep the following
constraints consistent for one bit $b_e$ per base edge $e$:

- A pair $e^i\mapsto e^j$ requires $b_e=i\mathbin{\oplus}j$.
- A pair $v^S\mapsto v^T$ requires $b_e=1$ exactly for $e\in S\mathbin{\triangle}T$
  among the edges incident to $v$.

The bits only have to realize the pairs on the board; they need not give an
isomorphism of the two companions.

## Depends on

- [The two parity companions of a multigraph](../cfi-companions.md)
- [The counting (bijective) $k$-pebble game](../bijective-game.md)

## Proof depends on

- [The plain $k$-pebble game](../plain-game.md): a common choice of the required bits preserves the adjacency and equality tests.

## Expansion

After lifting a label, count how many bits at a vertex without a pebble can be fixed
by the remaining labels. Construct one bijection for every possible next choice,
without requiring simultaneous parity corrections at all vertices.

## Sources

For the separation, see M. Grohe and M. Otto, *Pebble Games and Linear Equations*,
arXiv:1204.1990v3, §5.2, Theorem 5.17(1).
