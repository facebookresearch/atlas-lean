# Frobenius after Verschiebung multiplies by the prime

Fix a prime $p$ and a commutative ring $R$ with identity. On the ring $W_p(R)$ of $p$-typical Witt vectors, let $F$ be the Witt Frobenius and let $V$ be Verschiebung, which shifts the Witt coordinates one place to the right and inserts zero in the first place. For each $x\in W_p(R)$,

$$F(V(x))=p\,x.$$

The right side is the sum of $p$ copies of $x$ in the Witt ring. There is no characteristic restriction on $R$.

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1, 26 September 2014, Proposition 5.10(1), p. 18, with index set $\{1,p,p^2,\ldots\}$ and operator index $p$; Theorem 5.5, p. 16, for the coordinate shift.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.frobenius_verschiebung](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Identities.lean#L43 "WittVector.frobenius_verschiebung").
