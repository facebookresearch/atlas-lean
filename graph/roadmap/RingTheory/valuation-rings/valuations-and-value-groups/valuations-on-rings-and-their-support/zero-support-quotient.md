# Quotienting by the whole support gives zero support

Let $R$ be a commutative ring with identity and let $M$ be a linearly ordered commutative monoid with least, absorbing element $0$ and strictly order-preserving multiplication by each positive element. Let $v:R\to M$ be a multiplicative valuation and put $P=\{r\in R:v(r)=0\}$. On $R/P$ give $r+P$ the value $v(r)$. The support of this quotient valuation is the zero **ideal of $R/P$**: the only class assigned the absorbing value is the zero class.

## Sources

- Torsten Wedhorn, [*Adic Spaces*](https://arxiv.org/pdf/1910.05934v1), arXiv:1910.05934v1 (October 2019), Remark 1.25, p. 7, and the proof of Proposition and Definition 1.27, p. 8, for the passage to a quotient with zero support. The stated result uses a value monoid, not necessarily a group with zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Valuation.supp_quot_supp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Quotient.lean#L72 "Valuation.supp_quot_supp").
