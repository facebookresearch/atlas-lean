# Asymptotic infimum of rooted Cohn–Elkies quotients, as a statement

This is the statement that, for positive integer $d$ and $A_d=\inf_f Q(f)^{1/d}$ with the infimum over all admissible functions, $A_d/\sqrt d\to 1/\pi$; equivalently, there is a real sequence $e_d\to0$ with $A_d=(1/\pi+e_d)\sqrt d$ for every $d>0$. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 1: the lower side as (31) in the proof of Theorem 3.8, and the upper side as the radius $R=(1/\pi+o(1))\sqrt d$ produced in Section 4. The two-sided limit and its form for every $d>0$ are claimed statements of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), the fields `root_before_infimum` and `root_before_infimum_vanishing_error` of `PackingBounds.SharpFullCohnElkiesManuscriptConclusions`. The source is a preprint; no published version is listed.

## Depends on

- [Full Cohn–Elkies linear-programming bound](../full-cohn-elkies-linear-program.md)

## Proof depends on

- [Lower side of the rooted Cohn–Elkies limit, as a statement](lower-side-of-the-rooted-quotient-limit.md)
- [Sign-change radius of the constructed Fourier pair, as a statement](sign-change-radius-of-the-constructed-fourier-pair.md)
- The rescaling $F(x)=f_-(Rx)$ of the pair of Theorem 4.1 is admissible with $Q(F)=R^d$ (§4, p. 10).

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 1, "Exponential Growth Rate of the Cohn–Elkies Sphere Packing Linear Program" (version of 6 August 2026; a preprint): §3, (31) in the proof of Theorem 3.8, p. 10; §4, p. 10, and Theorem 4.1, p. 11.
- [Claimed statement: `root_before_infimum` and `root_before_infimum_vanishing_error`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/A_SpherePacking.lean#L82-L95)
