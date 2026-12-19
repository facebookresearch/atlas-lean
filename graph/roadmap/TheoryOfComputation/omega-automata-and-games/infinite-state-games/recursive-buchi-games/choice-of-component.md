# Choosing a tree-pair game at the initial vertex

Consider the final choice in the tree reduction of Hutagalung, Hundeshagen, Kuske, Lange and Lozes. For $1\le i\le n$, with $n\ge 1$, let $GH_i$ denote the component for the $i$th pair of rooted recursive trees. Suppose each $GH_i$ has been supplied as a recursive Büchi game with a legal starting vertex $r_i$. Form the disjoint union of these components and add a new initial vertex $v_I$ owned by player 0, with one edge to each $r_i$. Within each component keep its edges, owners and Büchi set.

Player 0 wins from $v_I$ exactly when player 0 wins some $GH_i$ from $r_i$. The move at $v_I$ chooses $i$; the rest of the play takes place in that component. This equivalence concerns only the final choice: it does not identify which tree pairs give winning components.

## Depends on

- [Branches of recursive trees](recursive-tree-branches.md)
- [The recursive Büchi winner problem](recursive-buchi-winner.md)

## Proof depends on

None.

## Sources

- M. Hutagalung, N. Hundeshagen, D. Kuske, M. Lange and É. Lozes, [“Multi-Buffer Simulations for Trace Language Inclusion”](https://doi.org/10.4204/EPTCS.226.15), *EPTCS* **226** (2016), §4, proof of Theorem 6, p. 219, paragraph beginning “Finally, we consider the disjoint union”.
