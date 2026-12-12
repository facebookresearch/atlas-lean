# Eventual kissing number upper bound with exponent 0.39661, as a statement

This is the statement that, in every sufficiently large integer dimension $n$, the kissing number $M(n,1/2)$ is at most $2^{0.39661n}$. The comparison is non-strict and the decimal is exact. The finite kissing number is converted to a real before comparison. Chapter 2 of OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science* states, in Remark 1.7, that hierarchy level 2 gives $\tau_n\le2^{(0.39661+o(1))n}$, compared with the optimized classical exponent $0.400944\ldots$ (p. 33; version of 6 August 2026); the form without the $o(1)$ term stated here is a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), `MetricCodes.Spherical.HigherHierarchy.NumericalMaximum.eventually_kissingNumber_lt_published`. The source is a preprint; no published version is listed.

## Depends on

- [Spherical code cardinality supremum](spherical-code-maximum.md)
- [Finiteness of the spherical code maximum](spherical-code-maximum-lt-top.md)

## Proof depends on

- [A certified level-two exponent at one half, as a statement](certified-level-two-exponent-at-one-half.md)
- [Eventual spherical code bound from a feasible interlacing, as a statement](eventual-code-bound-from-a-feasible-interlacing.md)
- [From a bound on every code to a bound on the maximum](maximum-bound-from-a-code-bound.md)
- [Spherical code rate bounded by the localized hierarchy, as a statement](localized-spherical-code-rate-upper-bound.md)

## Proof

- By [a certified level-two exponent at one half](certified-level-two-exponent-at-one-half.md), there are interlacing arrays $(a,b)$ at level $2$ with $\tfrac12<2\Gamma(a,b)$ and $\Phi(a,b)<0.39661$.
- By [the eventual spherical code bound from a feasible interlacing](eventual-code-bound-from-a-feasible-interlacing.md), applied to those arrays with $s=\tfrac12$ and $B=0.39661$, there is a dimension beyond which every admissible spherical code $C$ with cutoff $\tfrac12$ satisfies $|C|<2^{0.39661n}$.
- By [the passage from a bound on every code to a bound on the maximum](maximum-bound-from-a-code-bound.md), applied in each such dimension, $M(n,\tfrac12)\le2^{0.39661n}$ there.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): Remark 1.7, p. 33.
- [Claimed statement: `eventually_kissingNumber_lt_published`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L288-L292)
