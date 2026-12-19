# Every semigroup is isomorphic to a semigroup of transformations

Right multiplications embed every semigroup in the semigroup of all maps of a set to itself under composition.

**Theorem (right regular representation).** Let $S$ be a semigroup, a nonempty set with an associative binary operation. Let $S^1 = S$ if $S$ has an identity element, and otherwise let $S^1 = S \cup \{1\}$, the monoid obtained by adding a new element $1$ with $1x = x1 = x$ for all $x \in S$ and $11 = 1$. For a set $X$, let $\mathcal{T}_X$ be the semigroup of all maps from $X$ to $X$, with maps written on the right of their arguments and the product $\varphi\psi$ of $\varphi, \psi \in \mathcal{T}_X$ the composite that applies $\varphi$ first: $x(\varphi\psi) = (x\varphi)\psi$ for all $x \in X$. For $x \in S$, let $\rho_x \in \mathcal{T}_{S^1}$ be the map $s \mapsto sx$. Then the map $S \to \mathcal{T}_{S^1}$, $x \mapsto \rho_x$, is an injective [multiplication-preserving map](../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md): $\rho_{xy} = \rho_x \rho_y$ for all $x, y \in S$, and $\rho_x = \rho_y$ only if $x = y$. Hence $x \mapsto \rho_x$ is a [multiplicative equivalence](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md) from $S$ onto the subsemigroup $\{\rho_x : x \in S\}$ of $\mathcal{T}_{S^1}$, so $S$ is isomorphic to that subsemigroup (Theorem 1.22 of the source).

## Depends on

- [Multiplication-preserving maps and group homomorphisms](../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Isomorphism of groups](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

None.

## Sources

- A. J. Cain, *Nine Chapters on the Semigroup Art: Lecture notes for a tour through semigroups*, Porto & Lisbon, version 0.69.10 (2026-07-04), A4 screen-reading variant, <https://archive.org/details/cain_semigroups_a4_screen>, whose page numbers are used here: Chapter 1, "Basic concepts and examples", p. 1 (semigroups are nonempty) and p. 4 ($S^1$, and maps written on the right and composed left to right); "Binary relations", pp. 11–13 (composition of relations, $\mathcal{T}_X$ and Proposition 1.14); "Homomorphisms", p. 19 (homomorphisms, monomorphisms, isomorphism with the image, and Theorem 1.22, the right regular representation, with its proof).
