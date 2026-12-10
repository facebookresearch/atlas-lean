# An ideal is prime if and only if its quotient ring is an integral domain

Let $R$ be a commutative ring with identity and $\mathfrak p$ an ideal of $R$. Then $\mathfrak p$ is a [prime ideal](prime-ideal.md) if and only if the quotient ring $R/\mathfrak p$ is an integral domain: $R/\mathfrak p$ is not the zero ring and, for all $x, y \in R/\mathfrak p$, $xy = 0$ implies $x = 0$ or $y = 0$.

## Depends on

- [Prime ideal of a commutative ring](prime-ideal.md)
- [Quotient ring of a commutative ring by an ideal](../quotient-ring.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)

## Proof depends on

- [The preimage of a prime ideal under a ring homomorphism is prime](preimage-of-prime-ideal.md)

## Remarks

- Mathlib proves the equivalence for every ring and every two-sided ideal: [Ideal.Quotient.isDomain_iff_prime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Basic.lean#L93 "Ideal.Quotient.isDomain_iff_prime").

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, https://web.mit.edu/18.705/www/13Ed.pdf, Corollary (2.9), p. 8, with zerodivisors as in Definition (2.1), p. 7, and domains as in (2.3), p. 7: a domain is a nonzero ring with no nonzero zerodivisors.
- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 2, p. 4.
