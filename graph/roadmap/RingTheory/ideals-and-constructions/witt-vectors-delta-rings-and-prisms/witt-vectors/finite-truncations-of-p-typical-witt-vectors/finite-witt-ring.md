# The ring structure on a finite Witt vector

Fix a prime $p$, a commutative ring $R$ with identity, and a length $n\geq 0$. The set of $n$ Witt coordinates carries a commutative ring structure with identity, denoted $W_n(R)$. To compute a sum or product, extend the two tuples by zeros, add or multiply the resulting infinite $p$-typical Witt vectors, and retain the first $n$ coordinates. These are the truncated Witt operations, not a prescription to add and multiply the individual coordinates of $R^n$ separately.

## Related results

- [The coordinates of a finite Witt vector](coordinates-at-finite-length.md)

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (2014), Theorem 2.6, p. 6, and Corollary 2.10, p. 7, for the ring structure and the same Witt operation polynomials on nonempty truncation sets. The pinned construction also includes length zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TruncatedWittVector.instCommRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L269 "TruncatedWittVector.instCommRing").
