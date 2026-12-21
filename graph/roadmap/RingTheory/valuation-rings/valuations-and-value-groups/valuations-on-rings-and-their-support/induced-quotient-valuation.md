# Inducing a valuation on a quotient ring

Let $R$ be a commutative ring with identity and let $M$ be a linearly ordered commutative monoid with least, absorbing element $0$ and strictly order-preserving multiplication by each positive element. Let $v:R\to M$ be a multiplicative valuation. Given an ideal $J$ contained in $\operatorname{supp}(v)=v^{-1}(0)$, the **induced quotient valuation** takes its values in the same $M$ and is given on residue classes by

$$
 \bar v:R/J\longrightarrow M,\qquad \bar v(r+J)=v(r).
$$

The condition is $J\subseteq\operatorname{supp}(v)$, not equality with the support.

## Sources

- Torsten Wedhorn, [*Adic Spaces*](https://arxiv.org/pdf/1910.05934v1), arXiv:1910.05934v1 (October 2019), Remark 1.25, p. 7, for the value on classes modulo the support; Remark 4.4(2), p. 24, for a general ideal contained in it, in the group-valued setting. The stated result uses a value monoid, not necessarily a group with zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Valuation.onQuot](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Quotient.lean#L37 "Valuation.onQuot").
