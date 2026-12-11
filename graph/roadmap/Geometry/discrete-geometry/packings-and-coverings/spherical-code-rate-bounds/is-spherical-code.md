# Admissible spherical codes

A finite set $C$ in $\mathbb R^n$ is a spherical code at
cutoff $s$ if every point has norm one and distinct points of $C$ have inner product at most $s$.
The empty set is allowed, and neither the dimension nor the cutoff is restricted.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science* (updated August 6, 2026), a preprint, Chapter 2, Section 1 (p. 28), where a spherical code in the unit sphere has maximum inner product at most $s$ when distinct points have inner product at most $s$. https://cdn.openai.com/pdf/ten-proofs-oai.pdf
- Claimed statement: `SpherePacking.SphericalCode`, in OpenAI's formal development `openai/ten-proofs` at `94bc0feb`, `ComparatorChallenges/B_SphericalCodes.lean`, lines 151–157, expressed as a predicate on finite sets rather than a bundled type. https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L151-L157
