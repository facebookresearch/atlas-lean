# Direct images of subsemigroups

Let $M$ and $N$ be sets with binary multiplications, and let $f:M\to N$ preserve multiplication. For a subsemigroup $S$ of $M$, its direct image is the subsemigroup of $N$ whose elements are the $f(s)$ for $s\in S$, with multiplication inherited from $N$.

## Idea

If $f$ is injective, the image retains exactly which source elements belonged to $S$: pulling it back recovers $S$.

Sources:

- [Mathlib, `Subsemigroup.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subsemigroup/Operations.lean#L196 "Subsemigroup.map").
- [Mathlib, `Subsemigroup.comap_map_eq_of_injective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subsemigroup/Operations.lean#L322 "Subsemigroup.comap_map_eq_of_injective").

## Statements

- [Multiplicative image of a closed subset](multiplicative-image-of-a-closed-subset.md)
- [Pulling an injective image back to its source](pulling-an-injective-image-back-to-its-source.md) — For an injective map, this shows how to recover the original subsemigroup from its direct image.

## In Mathlib

- [Cartesian product of two subsemigroups](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subsemigroup/Operations.lean#L457 "Subsemigroup.prod")
- [Image and inverse image as an adjoint pair for inclusion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subsemigroup/Operations.lean#L228 "Subsemigroup.map_le_iff_le_comap")
