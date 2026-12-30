# Uniform lower bound on admissible Cohn–Elkies quotients, as a statement

This is the statement that there exists one sequence $\delta_d\ge0$ for every $d\in\mathbb N$, tending to zero, such that in every sufficiently large $d$ and for every admissible $f$ in that dimension,

$$Q(f)\ge \frac{2^d}{V_d}(\sqrt{e/(2\pi)}-\delta_d)^d.$$

The cutoff and the error sequence are independent of the test function. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 1, as Theorem 3.8 (p. 10 (not read; unverified); version of 6 August 2026), where the error sequence is not required to be nonnegative; the form with $\delta_d\ge0$ for every $d$ is a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), the field `universal_nonnegative_delta` of `PackingBounds.SharpFullCohnElkiesManuscriptConclusions`. The source is a preprint; no published version is listed.

## Depends on

- [Full Cohn–Elkies linear-programming bound](../full-cohn-elkies-linear-program.md)

## Proof depends on

- [Root limit of the full Cohn–Elkies bound, as a statement](root-limit-of-the-full-cohn-elkies-bound.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 1, "Exponential Growth Rate of the Cohn–Elkies Sphere Packing Linear Program" (version of 6 August 2026; a preprint): Theorem 3.8, p. 10 (not read; unverified).
- [Claimed statement: `universal_nonnegative_delta`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/A_SpherePacking.lean#L111-L118) (not read; unverified)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
