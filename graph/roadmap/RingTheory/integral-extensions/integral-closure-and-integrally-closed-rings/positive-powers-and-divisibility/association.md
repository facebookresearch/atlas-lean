# Association is reflected by equal positive exponents in an integrally closed domain

Let $R$ be an integral domain integrally closed in its fraction field. Two elements of $R$ are associates if one is the other multiplied by a unit of $R$. For $a,b\in R$ and any positive integer $n$,

$$\bigl(\exists u\in R^\times,\; a^n u=b^n\bigr)\quad\Longleftrightarrow\quad \bigl(\exists v\in R^\times,\; a v=b\bigr).$$

This compares association, not equality of the bases. The statement does not exclude zero, require a factorization into irreducibles, or require $n$ to be invertible in $R$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Definition (10.30), p. 64, for the integrally closed domain hypothesis. The equivalence about associates under a positive power is credited to the pinned declaration, not to the book.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Associated.pow_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean#L343 "Associated.pow_iff").
