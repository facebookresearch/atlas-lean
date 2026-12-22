# An ideal is prime if and only if its quotient ring is an integral domain

Let $R$ be a commutative ring with identity and $\mathfrak p$ an ideal of $R$. Then $\mathfrak p$ is a prime ideal if and only if the quotient ring $R/\mathfrak p$ is an integral domain: $R/\mathfrak p$ is not the zero ring and, for all $x, y \in R/\mathfrak p$, $xy = 0$ implies $x = 0$ or $y = 0$.

## Remarks

- Mathlib proves the equivalence for every ring and every two-sided ideal: [Ideal.Quotient.isDomain_iff_prime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Basic.lean#L93 "Ideal.Quotient.isDomain_iff_prime").

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, https://web.mit.edu/18.705/www/13Ed.pdf, Corollary (2.9), p. 8, with zerodivisors as in Definition (2.1), p. 7, and domains as in (2.3), p. 7: a domain is a nonzero ring with no nonzero zerodivisors.
- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 2, p. 4.
