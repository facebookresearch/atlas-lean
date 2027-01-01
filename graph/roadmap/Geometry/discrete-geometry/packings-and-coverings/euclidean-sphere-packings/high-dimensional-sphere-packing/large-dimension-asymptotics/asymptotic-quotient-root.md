# Asymptotic infimum of rooted Cohn–Elkies quotients, as a statement

This is the statement that, for positive integer $d$ and $A_d=\inf_f Q(f)^{1/d}$ with the infimum over all admissible functions, $A_d/\sqrt d\to 1/\pi$; equivalently, there is a real sequence $e_d\to0$ with $A_d=(1/\pi+e_d)\sqrt d$ for every $d>0$. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 1: the lower side as (31) in the proof of Theorem 3.8, and the upper side as the radius $R=(1/\pi+o(1))\sqrt d$ produced in Section 4 (p. 10; Theorem 4.1, p. 11 (not read; unverified); version of 6 August 2026). The two-sided limit and its form for every $d>0$ are claimed statements of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), the fields `root_before_infimum` and `root_before_infimum_vanishing_error` of `PackingBounds.SharpFullCohnElkiesManuscriptConclusions`. The source is a preprint; no published version is listed.

## Depends on

- [Full Cohn–Elkies linear-programming bound](../full-cohn-elkies-linear-program.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 1, "Exponential Growth Rate of the Cohn–Elkies Sphere Packing Linear Program" (version of 6 August 2026; a preprint): (31), p. 10; Section 4, p. 10, and Theorem 4.1, p. 11 (not read; unverified).
- [Claimed statement: `root_before_infimum` and `root_before_infimum_vanishing_error`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/A_SpherePacking.lean#L82-L95) (not read; unverified)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
