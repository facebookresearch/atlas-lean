# Choosing a Büchi game at a new initial vertex

Take a finite nonempty family of recursive Büchi games $K_1,\ldots,K_n$ with initial vertices $r_1,\ldots,r_n$. Form their disjoint union, keeping each component's edges, owners and Büchi set. Add a fresh initial vertex owned by player 0, outside the Büchi set, with an edge to each $r_i$ and no other edges incident to it.

Player 0 wins the resulting game exactly when player 0 wins at least one $K_i$ from $r_i$. The initial move chooses the component, and the rest of the play is a play of that component with the same winner.

## Depends on

- [The recursive Büchi winner problem](recursive-buchi-winner.md)

## Proof depends on

None.

## Sources

- M. Hutagalung, N. Hundeshagen, D. Kuske, M. Lange and É. Lozes, [“Multi-Buffer Simulations for Trace Language Inclusion”](https://doi.org/10.4204/EPTCS.226.15), *EPTCS* **226** (2016), §4, proof of Theorem 6, p. 219, paragraph beginning “Finally, we consider the disjoint union”. This is the initial-choice step, with the component games denoted by $K_i$.
