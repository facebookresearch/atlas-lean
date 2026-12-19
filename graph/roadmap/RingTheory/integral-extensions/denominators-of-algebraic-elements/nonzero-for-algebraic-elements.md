# An algebraic element has nonzero denominator

Let $R$ be a commutative ring with identity in which every ideal is principal, and let $S$ be a commutative $R$-algebra with structure map $\iota:R\to S$. Suppose $x\in S$ is algebraic over $R$: some nonzero polynomial in $R[T]$ evaluates to zero at $x$. Then its denominator $d_R(x)$ is nonzero in $R$. Here $d_R(x)$ is the chosen generator of the ideal of scalars $r$ such that $\iota(r)x$ is integral over $R$. The conclusion concerns that generator, rather than just the existence of some integral multiple.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08 (19 July 2020), Proposition 2.6, p. 28, for the existence of a nonzero clearing scalar when the base is a domain and the element in an extension field is algebraic over its fraction field. The pinned result is nonvanishing of the chosen denominator over a principal ideal ring.
- Deepesh Singhal and Yuxin Lin, [*Primes in denominators of algebraic numbers*](https://arxiv.org/pdf/2211.13822v2), arXiv:2211.13822v2 (15 December 2022), §1, p. 1, notation following Question 1.1, for positivity of the usual integer denominator of an algebraic number.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsAlgebraic.denominator_ne_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/Denominator.lean#L83 "IsAlgebraic.denominator_ne_zero").
