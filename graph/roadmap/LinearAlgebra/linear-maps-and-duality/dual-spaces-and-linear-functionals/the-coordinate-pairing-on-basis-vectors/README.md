# The coordinate pairing on basis vectors

Let $(b_i)$ be a basis of a module $M$ over a commutative semiring $R$, with decidable equality on its index type. The basis-induced dual map (`Module.Basis.toDual`) sends a vector of $M$ to a linear functional on $M$ using its basis coordinates. For a basis vector $b_i$, that functional takes value one at $b_i$ and zero at $b_j$ for $j\ne i$.

## Idea

Testing on the basis isolates an individual coefficient. The identity matrix of these evaluations does not require the basis to have finitely many indices.

## Statements

- [The matrix of a basis-induced dual map](the-matrix-of-a-basis-induced-dual-map.md)
