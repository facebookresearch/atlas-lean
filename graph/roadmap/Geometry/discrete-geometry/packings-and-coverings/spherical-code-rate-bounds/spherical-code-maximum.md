# Spherical code cardinality supremum

For dimension $n$ and cutoff $s$, take the supremum
$M(n,s)$ of the cardinalities of admissible finite sets in $\mathbb N\cup\{\infty\}$. This is
zero if all admissible sets are empty, and infinity if their sizes are unbounded. By
`isSphericalCode_half_iff`, the supremum at $s=1/2$ also counts the largest kissing
configuration in dimension $n$.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science* (updated August 6, 2026), a preprint, Chapter 2, Section 1 (p. 28), where $A(n,s)$ is the largest size of a spherical code in the unit sphere of $\mathbb R^n$ with maximum inner product at most $s$. https://cdn.openai.com/pdf/ten-proofs-oai.pdf
- Claimed statement: `SpherePacking.sphericalCodeNumber` and `SpherePacking.kissingNumber`, in OpenAI's formal development `openai/ten-proofs` at `94bc0feb`, `ComparatorChallenges/B_SphericalCodes.lean`, lines 159–163. https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L159-L163
