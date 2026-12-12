# Free groups on two sets are isomorphic exactly when the sets have the same cardinality

Let $X$ and $Y$ be sets, and let $F(X)$ and $F(Y)$ be the free groups on them. Then $F(X)$ and $F(Y)$ are isomorphic if and only if $X$ and $Y$ have the same cardinality. The sets may be infinite.

## Depends on

- [Universal property of the free group on a set](universal-property-of-free-groups.md)
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Universal property of the free group on a set](universal-property-of-free-groups.md)
- [All free generating sets of a free group have the same cardinality](free-bases-have-the-same-cardinality.md)

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025), [author-hosted notes](https://www.jmilne.org/math/CourseNotes/GT.pdf), Chapter 2, the paragraph after Theorem 2.6 (p. 34), stated there without proof with references to Rotman and Hall.
- Mathlib builds the two directions as data: an isomorphism $F(X)\cong F(Y)$ from a bijection $X\to Y$ (`FreeGroup.freeGroupCongr` in `Mathlib.GroupTheory.FreeGroup.Basic`) and a bijection $X\to Y$ from an isomorphism $F(X)\cong F(Y)$ (`Equiv.ofFreeGroupEquiv` in `Mathlib.GroupTheory.FreeGroup.GeneratorEquiv`).
