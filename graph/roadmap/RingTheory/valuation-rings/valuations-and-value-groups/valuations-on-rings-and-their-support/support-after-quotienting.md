# The support ideal after passing to a quotient

Let $R$ be a commutative ring with identity and let $M$ be a linearly ordered commutative monoid with least, absorbing element $0$ and strictly order-preserving multiplication by each positive element. Let $v:R\to M$ be a multiplicative valuation with support ideal $P=v^{-1}(0)$. Let $J\subseteq P$ be an ideal and $\bar v$ the induced valuation on $R/J$. If $q:R\to R/J$ denotes the quotient map, then

$$
 \operatorname{supp}(\bar v)=q(P)=P/J
$$

as ideals of $R/J$. In particular the formula uses the image of $P$ in the quotient ring, not its inverse image in $R$.

## Sources

- Torsten Wedhorn, [*Adic Spaces*](https://arxiv.org/pdf/1910.05934v1), arXiv:1910.05934v1 (October 2019), Remarks 1.24(2) and 1.25, p. 7, for support under pullback and passage to the support quotient, and Remark 4.4(2), p. 24, for descent along a general quotient. The ideal-image formula for a fixed value monoid is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Valuation.supp_quot](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Quotient.lean#L62 "Valuation.supp_quot").
