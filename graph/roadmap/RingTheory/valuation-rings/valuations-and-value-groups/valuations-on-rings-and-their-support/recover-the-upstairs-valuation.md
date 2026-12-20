# Pulling an induced quotient valuation back to the original ring

Let $R$ be a commutative ring with identity and let $M$ be a linearly ordered commutative monoid with least, absorbing element $0$ and strictly order-preserving multiplication by each positive element. Let $v:R\to M$ be a multiplicative valuation and $J\subseteq v^{-1}(0)$ an ideal. Form the induced valuation $\bar v:R/J\to M$ and let $q:R\to R/J$ be the quotient homomorphism. Then the pullback $\bar v\circ q$ equals $v$ as a valuation on $R$, not just up to a change of value monoid.

## Sources

- Torsten Wedhorn, [*Adic Spaces*](https://arxiv.org/pdf/1910.05934v1), arXiv:1910.05934v1 (October 2019), Remark 4.4(2), p. 24, for the quotient correspondence on equivalence classes of valuations taking values in ordered groups with zero. Here the target is a fixed ordered monoid with zero.
- Torsten Wedhorn, [*Adic Spaces*](https://arxiv.org/pdf/1910.05934v1), arXiv:1910.05934v1 (October 2019), Remark 1.25, p. 7, for the explicit formula on classes when dividing by the entire support.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Valuation.onQuot_comap_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Quotient.lean#L45 "Valuation.onQuot_comap_eq").
