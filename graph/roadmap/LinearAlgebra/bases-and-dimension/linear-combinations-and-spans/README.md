# Linear combinations and spans

For a family of vectors in a module over a semiring, the image of the map from finitely supported coefficient families to their linear combinations is precisely the submodule spanned by the vectors.

## Idea

For the single generator $(2,0)$ in the integer plane, the combination map sends $n$ to $(2n,0)$. Its image is the even horizontal lattice, not the whole horizontal axis.

## Statements

- [The image of the linear combination map](the-image-of-the-linear-combination-map.md) (`Finsupp.range_linearCombination`)
- [Membership in the span of one vector](membership-in-the-span-of-one-vector.md) (`Submodule.mem_span_singleton`)
- [The linear combination map for a finite family](linear-combination-map-for-a-finite-family.md): the map on all coefficient functions for a finite index set.
- [Agreement of linear combination maps on a finite index set](agreement-of-linear-combination-maps-on-a-finite-index-set.md): compatibility with the finitely supported map in the main statement.

## In Mathlib

- [`Finsupp.span_single_image`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Finsupp/Span.lean#L70 "Finsupp.span_single_image"): taking spans in one coordinate of a finitely supported function.
- [`Submodule.map_span`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Span/Basic.lean#L72 "Submodule.map_span"): transporting spans along a linear map.
