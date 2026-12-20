# Inverses of multiplicative equivalences

Let $M$ and $N$ be sets with binary multiplications, and let $e:M\to N$ be a multiplication-preserving bijection equipped with its inverse. Its inverse equivalence from $N$ to $M$ uses $e^{-1}$ as its forward map and $e$ as its inverse. It too preserves multiplication. Neither multiplication needs an identity or associativity.

## Idea

To pull a product back, first pull back its two factors: applying the original bijection sends the product of those preimages to the original product, which determines its preimage uniquely.

Sources:

- [Mathlib, `MulEquiv.symm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Equiv/Defs.lean#L278 "MulEquiv.symm").
- [Mathlib, `MulEquiv.symm_map_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Equiv/Defs.lean#L272 "MulEquiv.symm_map_mul").

## Statements

- [Reversing a multiplication-preserving equivalence](reversing-a-multiplication-preserving-equivalenc.md)
- [Following the inverse by the original equivalence](following-the-inverse-by-the-original-equivalenc.md) — This checks one of the two inverse laws at the level of multiplicative equivalences themselves.
