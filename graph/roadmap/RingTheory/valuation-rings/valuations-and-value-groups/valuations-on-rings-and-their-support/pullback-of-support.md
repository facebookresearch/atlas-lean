# The support of a pulled-back valuation

Let $u:S\to R$ be a unital homomorphism of commutative rings and $v:R\to M$ a multiplicative valuation. Let $M$ be a linearly ordered commutative monoid whose absorbing zero is least and in which multiplication by a positive element preserves strict inequalities. The pullback is the valuation $v\circ u$ on $S$. Its support is the contraction of the support of $v$:

$$
 \operatorname{supp}(v\circ u)=u^{-1}\bigl(\operatorname{supp}(v)\bigr).
$$

This is an equality of ideals of $S$, with no injectivity or surjectivity requirement on $u$.

## Sources

- Torsten Wedhorn, [*Adic Spaces*](https://arxiv.org/pdf/1910.05934v1), arXiv:1910.05934v1 (October 2019), Remark 1.24(2), p. 7, for contraction under a ring map when the nonzero values lie in an ordered group. The stated result uses a value monoid, not necessarily a group with zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Valuation.comap_supp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Basic.lean#L1064 "Valuation.comap_supp").
