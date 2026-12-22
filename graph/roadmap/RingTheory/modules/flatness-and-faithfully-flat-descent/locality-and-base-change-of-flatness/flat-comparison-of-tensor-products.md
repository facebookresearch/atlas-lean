# Flatness of the comparison map between tensor products

Let $R\to S$ be a unital homomorphism of commutative rings. Let $T$ and $U$ be commutative $S$-algebras with identity. Their $R$-algebra structures are the ones induced through $S$. Take all four rings in a common universe.

Suppose multiplication $S\otimes_R S\to S$ is flat. Then the comparison map

$$
T\otimes_R U\longrightarrow T\otimes_S U,\qquad
 t\otimes_R u\longmapsto t\otimes_S u
$$

is flat as a ring homomorphism. Here $t\in T$ and $u\in U$. Flatness of a ring map means that its target is flat as a module over its source via that map. Neither $T$ nor $U$ needs to be flat over $S$.

## Sources

- The Mathlib Community, *mathlib4*, [`RingHom.Flat.mapOfCompatibleSMul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RingHom/Flat.lean#L249-L271), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
