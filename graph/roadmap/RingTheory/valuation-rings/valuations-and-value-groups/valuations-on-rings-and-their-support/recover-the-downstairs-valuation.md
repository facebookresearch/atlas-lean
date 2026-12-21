# Descending a pulled-back valuation recovers the quotient valuation

Let $R$ be a commutative ring with identity and let $M$ be a linearly ordered commutative monoid with least, absorbing element $0$ and strictly order-preserving multiplication by each positive element. Given any ideal $J$ and a multiplicative valuation $w:R/J\to M$, first pull $w$ back along $q:R\to R/J$. The valuation $w\circ q$ vanishes on $J$ and so has an induced valuation on $R/J$. This induced valuation equals the original $w$ as a valuation with fixed target $M$.

## Sources

- Torsten Wedhorn, [*Adic Spaces*](https://arxiv.org/pdf/1910.05934v1), arXiv:1910.05934v1 (October 2019), Remark 4.4(2), p. 24, for the quotient correspondence on equivalence classes of valuations taking values in ordered groups with zero. Here the target is a fixed ordered monoid with zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Valuation.comap_onQuot_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Quotient.lean#L55 "Valuation.comap_onQuot_eq").
