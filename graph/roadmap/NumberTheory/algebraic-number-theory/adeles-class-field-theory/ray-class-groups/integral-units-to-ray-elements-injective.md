# Integral units embed injectively into the ray elements

Let $K$ be a number field with
ring of integers $\mathcal{O}_K$ and let $\mathfrak{m}$ be a modulus of $K$. The homomorphism
from $\mathcal{O}_K^\times$ to the group of ray elements for $\mathfrak{m}$ that sends a unit to
its image in $K^\times$ is injective.

## Remarks

In general, if $M$ and $N$ are types each equipped with a multiplication and a two-sided identity, $f \colon M \to N$ is a map preserving multiplication and the identity, and $s \subseteq N$ is a subset containing the identity and the image of $f$ and closed under multiplication, then the codomain restriction of $f$ to $s$ is injective if and only if $f$ is injective.

## Sources

- Mathlib, [`MonoidHom.injective_codRestrict`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Operations.lean#L769 "MonoidHom.injective_codRestrict"), for the remark.
