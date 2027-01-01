# Eventual spherical code bound from a feasible interlacing, as a statement

This is the statement that the following holds. Fix $0<s<1$. For every level $r$, real exponent $B$, and interlacing arrays $(a,b)$ at level $r$ with $s<2\Gamma(a,b)$ and $\Phi(a,b)<B$, every spherical code $C$ with cutoff $s$ in every sufficiently large dimension $n$ satisfies $|C|<2^{Bn}$. The dimension cutoff may depend on the arrays and $B$, not on the code. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as Theorem 1.2 (p. 31 (not read; unverified); version of 6 August 2026), in the form $A(n,s)\le2^{(\Phi_r(a,b)+o(1))n}$; the strict form stated here is a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), the first conjunct of `main_general`. The source is a preprint; no published version is listed.

## Depends on

- [Admissible spherical codes](../is-spherical-code.md)
- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): Theorem 1.2, p. 31 (not read; unverified).
- [Claimed statement: `main_general`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L266-L273) (not read; unverified)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
