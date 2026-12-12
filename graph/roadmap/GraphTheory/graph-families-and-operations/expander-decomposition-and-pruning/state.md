# State

A game state: a multigraph (Mathlib `Graph`) with vertices in `V` whose edges carry
identities in `ℕ × V`. In the game, the edge `(t, x)` is the edge added in round `t` at the
vertex `x` of that round's chosen side.
