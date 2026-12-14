# Eventual spherical code bound from a feasible interlacing, as a statement

This is the statement that the following holds. Fix $0<s<1$. For every level $r$, real exponent $B$, and interlacing arrays $(a,b)$ at level $r$ with $s<2\Gamma(a,b)$ and $\Phi(a,b)<B$, every spherical code $C$ with cutoff $s$ in every sufficiently large dimension $n$ satisfies $|C|<2^{Bn}$. The dimension cutoff may depend on the arrays and $B$, not on the code. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as Theorem 1.2 (p. 31; version of 6 August 2026), in the form $A(n,s)\le2^{(\Phi_r(a,b)+o(1))n}$; the strict form stated here is the first conjunct of `main_general` in OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), where it carries a complete Lean proof. The preprint has no published version listed.

## Depends on

- [Admissible spherical codes](../is-spherical-code.md)
- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)

## Expansion

Break the proof down: state the representation graphs of the source's §4 and the two-point certificates built on them, then its spectral calculation (Lemma 7.2) and its dimension estimate (Lemma A.1), before the passage from them to the bound.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): Theorem 1.2, p. 31.
- OpenAI, `openai/ten-proofs` at revision `94bc0feb`: [`main_general`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean), lines 114327 to 114334, a complete Lean proof checked by Comparator against [the challenge statement](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L266-L273) ([configuration](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.json); check documented in [`ComparatorChallenges/README.md`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/README.md)); its first conjunct is the statement above.
