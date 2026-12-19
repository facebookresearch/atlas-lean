# Pullback from a quotient vanishes on its defining ideal

Let $R$ be a commutative ring with identity and let $M$ be a linearly ordered commutative monoid with least, absorbing element $0$ and strictly order-preserving multiplication by each positive element. Fix any ideal $J$ of $R$ and a multiplicative valuation $w:R/J\to M$. Let $q:R\to R/J$ be the quotient map. Then

$$
 J\subseteq \operatorname{supp}(w\circ q).
$$

This conclusion is containment; $w$ may vanish on nonzero classes of $R/J$.

## Sources

- Torsten Wedhorn, [*Adic Spaces*](https://arxiv.org/pdf/1910.05934v1), arXiv:1910.05934v1 (October 2019), Remark 4.4(2), p. 24, for the quotient correspondence on equivalence classes of valuations taking values in ordered groups with zero. Here the target is a fixed ordered monoid with zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Valuation.self_le_supp_comap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Quotient.lean#L49 "Valuation.self_le_supp_comap").
