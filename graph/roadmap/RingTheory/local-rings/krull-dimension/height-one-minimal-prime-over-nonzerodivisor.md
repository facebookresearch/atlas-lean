# A prime minimal over a nonzerodivisor of a Noetherian ring has height one

Let $R$ be a commutative Noetherian ring with identity, let $x \in R$ be a nonzerodivisor, meaning that $xy = 0$ with $y \in R$ forces $y = 0$, and let $\mathfrak p$ be a prime ideal of $R$ that is minimal among the prime ideals containing $x$. Then $\mathfrak p$ has [height](height-of-prime-ideal.md) exactly $1$.

## Depends on

- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Height of a prime ideal](height-of-prime-ideal.md)

## Proof depends on

- [A prime of a Noetherian ring has height at most r exactly when it is minimal over an ideal with r generators](height-at-most-r-iff-minimal-over-r-generators.md)
- [Every element of a minimal prime ideal is a zero divisor](minimal-prime-consists-of-zero-divisors.md)

## Remarks

- Without the hypothesis on $x$, [Krull's principal ideal theorem for commutative Noetherian rings](../krull-principal-ideal-theorem.md) still gives height at most $1$.
- Mathlib's [Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/KrullsHeightTheorem.lean#L140 "Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors") states, for a nonzerodivisor $x$ that is not a unit, that the least height of a prime minimal over $(x)$ is $1$.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, author-hosted at https://web.mit.edu/18.705/www/13Ed.pdf, Section 21 (Dimension), Theorem (21.10) (Krull Principal Ideal) and its proof.
- Andreas Gathmann, *Commutative Algebra*, class notes, TU Kaiserslautern, 2013/14, https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf, Chapter 11 (Dimension), Corollary 11.19.
