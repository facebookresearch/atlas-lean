# Rank–nullity theorem

Let $R$ be a ring satisfying Mathlib's rank–nullity condition: module ranks are attained by independent sets, and rank is additive for a submodule and its quotient. For an $R$-linear map, the sum of the cardinal ranks of its image and its kernel equals the cardinal rank of its domain.

## Idea

Passing to the quotient by the kernel removes exactly the vectors invisible to the map. This quotient is linearly equivalent to the image.

## Statements

- [Cardinal ranks of the image and kernel](cardinal-ranks-of-the-image-and-kernel.md) (`LinearMap.rank_range_add_rank_ker`)

## In Mathlib

- [Rank additivity for a vector subspace and its quotient over a division ring (`rank_quotient_add_rank_of_divisionRing`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/DivisionRing.lean#L56 "rank_quotient_add_rank_of_divisionRing").
