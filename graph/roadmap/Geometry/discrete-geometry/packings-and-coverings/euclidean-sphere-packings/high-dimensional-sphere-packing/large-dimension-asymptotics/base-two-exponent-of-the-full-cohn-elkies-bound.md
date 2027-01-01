# Logarithmic exponents of the full Cohn–Elkies bound, as a statement

This is the statement that, as $d\to\infty$ through the natural numbers,

$$\frac{\log B_d}{d}\longrightarrow \tfrac12\log(e/(2\pi)),\qquad
\frac{\log_2 B_d}{d}\longrightarrow -c_2,
\quad c_2=\tfrac12\log_2(2\pi/e).$$

In particular there is a real sequence $e_d\to0$ such that eventually $B_d=2^{-(c_2+e_d)d}$. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 1, as the consequence $\mathrm{LP}_d=2^{-(\alpha_*+o(1))d}$ of Theorem 1.1, where $\alpha_*$ is the constant written $c_2$ here (p. 2 (not read; unverified); version of 6 August 2026). The two logarithmic-rate forms are claimed statements of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`): `PackingBounds.FullMain.exact_binary_exponent` and the fields `natural_logarithmic_rate` and `base_two_vanishing_exponential_error` of `PackingBounds.SharpFullCohnElkiesManuscriptConclusions`. The source is a preprint; no published version is listed.

## Depends on

- [Full Cohn–Elkies linear-programming bound](../full-cohn-elkies-linear-program.md)

## Proof depends on

- [Root limit of the full Cohn–Elkies bound, as a statement](root-limit-of-the-full-cohn-elkies-bound.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 1, "Exponential Growth Rate of the Cohn–Elkies Sphere Packing Linear Program" (version of 6 August 2026; a preprint): Theorem 1.1 and the sentence after it, p. 2 (not read; unverified).
- [Claimed statement: `PackingBounds.FullMain.exact_binary_exponent`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/A_SpherePacking.lean#L153-L160) (not read; unverified)
- [Claimed statement: `PackingBounds.SharpFullCohnElkiesManuscriptConclusions`, fields `natural_logarithmic_rate` and `base_two_vanishing_exponential_error`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/A_SpherePacking.lean#L100-L139) (not read; unverified)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
