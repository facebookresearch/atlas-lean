# Infinitely many indeterminates give infinite Krull dimension over a nonzero ring

Let $R$ be a commutative ring with identity with $1\ne0$, and let $I$ be an infinite set. The polynomial ring $R[X_i\mid i\in I]$ has infinite Krull dimension: it has chains of prime ideals of arbitrarily large finite length. The coefficient ring need not be Noetherian, a domain or finite-dimensional in the sense of Krull dimension.

## Sources

- Andrew Snowden, [*Infinite-dimensional methods in commutative algebra*](https://pages.uoregon.edu/belias/WARTHOG/infcomm/LectureNotes/warthog.pdf), 8 July 2022, Lecture 5, Exercise 5.2, p. 19, applied to the zero ideal in the infinite polynomial ring over a field; compare Example 5.1, p. 17. The pinned assertion allows any nonzero commutative ring as coefficient ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ringKrullDim_mvPolynomial_of_infinite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/NonZeroDivisors.lean#L120 "ringKrullDim_mvPolynomial_of_infinite").
