# Moving one crossing on a grid of squares

Let $k\ge1$ and $N\ge k+4$. Use the toroidal grid $(\mathbb Z/N\mathbb Z)^2$ with unit horizontal and vertical steps. Replace each grid point by a four-cycle of base vertices named north, east, south and west in cyclic order. Join east to west at the next point to the east, and north to south at the next point to the north. This is a connected simple cubic base graph.

Construct two uncoloured cubic parity graphs over this base with the same port assignments and reference centres. In one use only uncrossed matchings and in the other cross exactly one. The two graphs have different answers to the consistent-choice query, but player II wins the bijective $k$-pebble game from the empty position.

## Depends on

- [Consistent choices in cubic parity graphs](consistent-choices-in-cubic-parity-graphs.md)
- [The counting pebble game](pebble-games/bijective-game.md)

## Proof depends on

- [Reading cubic parity from six-cycles](reading-cubic-parity-from-six-cycles.md)

## Expansion

Maintain one mismatched base edge on a horizontal row with no pebbled copies. After a placement, move it through unoccupied copies using an unoccupied column if the row was hit. The announced bijection must precede the placement.

## Sources

Derived here. J. Cai, M. Fürer and N. Immerman, *An optimal lower bound on the number of variables for graph identification*, Combinatorica 12 (1992), 389–410, for the parity construction. The uncoloured formulation here is a variant.
