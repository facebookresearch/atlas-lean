# Eventual kissing number upper bound with exponent 0.39661, as a statement

This is the statement that, in every sufficiently large integer dimension $n$, the kissing number $M(n,1/2)$ is at most $2^{0.39661n}$. The comparison is non-strict and the decimal is exact. The finite kissing number is converted to a real before comparison. Chapter 2 of OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science* states, in Remark 1.7, that hierarchy level 2 gives $\tau_n\le2^{(0.39661+o(1))n}$, compared with the optimized classical exponent $0.400944\ldots$ (p. 33 (not read; unverified); version of 6 August 2026); the form without the $o(1)$ term stated here is a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), `MetricCodes.Spherical.HigherHierarchy.NumericalMaximum.eventually_kissingNumber_lt_published`. The source is a preprint; no published version is listed.

## Depends on

- [Spherical code cardinality supremum](../spherical-code-maximum.md)
- [Finiteness of the spherical code maximum](../spherical-code-maximum-lt-top.md)

## Proof depends on

- [Spherical code rate bounded by the localized hierarchy, as a statement](../variational-rate-bounds/localized-spherical-code-rate-upper-bound-statement.md)

## Expansion

Certify a sufficiently strong exponent at s=1/2 with rigorous enclosures and verify that the asymptotic bound gives an eventual unscaled upper bound with the stated decimal (derived, not stated in the source).

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): Remark 1.7, p. 33 (not read; unverified).
- [Claimed statement: `eventually_kissingNumber_lt_published`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L288-L292) (not read; unverified)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
