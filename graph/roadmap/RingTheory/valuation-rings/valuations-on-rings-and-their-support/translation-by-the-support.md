# Adding an element of the support does not change a value

Let $R$ be a commutative ring with identity and let $M$ be a linearly ordered commutative monoid with least, absorbing element $0$ and strictly order-preserving multiplication by each positive element. Let $v:R\to M$ be a multiplicative valuation, and let $r,s\in R$. If $s$ belongs to the support of $v$, meaning $v(s)=0$, then $v(r+s)=v(r)$. There is no restriction on $r$.

## Sources

- Torsten Wedhorn, [*Adic Spaces*](https://arxiv.org/pdf/1910.05934v1), arXiv:1910.05934v1 (October 2019), Remark 1.25, p. 7, the well-definedness argument using addition of an element of the support. The stated result uses a value monoid, not necessarily a group with zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Valuation.map_add_supp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Basic.lean#L1054 "Valuation.map_add_supp").
