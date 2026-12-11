# The exponent vector of a factorization

Let $M$ be a commutative unique factorization monoid with zero and decidable equality. Fix a normalization, so that a factor is recorded by a chosen representative of its associate class. For $a\in M$, write $L(a)$ for its multiset of normalized irreducible factors. Define the **exponent vector** $F(a)$ by

$$F(a)(p)=\text{the number of occurrences of }p\text{ in }L(a)\qquad(p\in M).$$

The coordinates are indexed by elements of $M$, not by positions in a list. Only finitely many are nonzero, so $F(a)$ belongs to the set of finitely supported functions from $M$ to the natural numbers. A coordinate tests the specified representative $p$, not an arbitrary associate of it.

## Sources

- A. Geroldinger and Q. Zhong, [*Factorization theory in commutative monoids*](https://doi.org/10.1007/s00233-019-10079-0), *Semigroup Forum* **100** (2020), 22–51, §2.1, the displayed representation of an element of the free abelian monoid and the following definition of support, for the exponent notation on a free abelian monoid. The indexing by normalized elements of a monoid with zero is the pinned construction.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [factorization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/UniqueFactorizationDomain/Finsupp.lean#L32 "factorization").
