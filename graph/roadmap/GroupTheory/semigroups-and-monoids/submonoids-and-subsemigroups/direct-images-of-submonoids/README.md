# Direct images of submonoids

Let $M$ and $N$ be sets with binary multiplications and two-sided identities, and let $f:M\to N$ preserve multiplication and identity. For a submonoid $S$ of $M$, its direct image under $f$ is the submonoid of $N$ with carrier $\{f(s):s\in S\}$, identity $1_N$ and multiplication inherited from $N$.

## Idea

To check whether an image lies in a target submonoid, pull that submonoid back instead: every element of the source submonoid must land inside it. There is no need to enumerate the image.

Sources:

- [Mathlib, `Submonoid.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Operations.lean#L203 "Submonoid.map").
- [Mathlib, `Submonoid.map_le_iff_le_comap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Operations.lean#L245 "Submonoid.map_le_iff_le_comap").

## Statements

- [The image submonoid under a homomorphism](the-image-submonoid-under-a-homomorphism.md)
- [Testing image containment using an inverse image](testing-image-containment-using-an-inverse-image.md) — This tests an upper bound on the image submonoid by an equivalent containment in the source.

## In Mathlib

- [The submonoid of pairs from two submonoids](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Operations.lean#L467 "Submonoid.prod")
- [Testing containment of a finite product by the images of its coordinate inclusions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Finite.lean#L64 "Submonoid.pi_le_iff")
