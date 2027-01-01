# Spherical code rate bounded by the closed hierarchy, as a statement

This is the statement that for every real $0<s<1$, the asymptotic spherical code rate satisfies $R(s)\le L_{\rm cl}(s)$. The infimum uses $s\le2\Gamma$ at an interlacing tuple, not only $s<2\Gamma$. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as the consequence of Theorem 1.2 with the non-strict constraint $2\Gamma_r\ge s$ (p. 31 (not read; unverified); version of 6 August 2026); the form stated here is a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), the second conjunct of `main_general`. The source is a preprint; no published version is listed.

The bound these results are compared with is Kabatianskii and Levenshtein's of 1978, which the chapter writes $B_{\rm KL}$ (p. 30). Cohn and Zhao state that "the current best upper bound in all sufficiently high dimensions is due to Kabatiansky and Levenshtein in 1978" for sphere packing, and that they "revisit their argument and improve their bound by a constant factor" (*Duke Mathematical Journal*, 2014, abstract).

## Depends on

- [Asymptotic spherical code rate](../spherical-code-maximum-and-rate.md)
- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)

## Proof depends on

- [Eventual spherical code bound from a feasible interlacing, as a statement](eventual-code-bound-from-a-feasible-interlacing.md)
- [Strict refinement of a weakly feasible spherical-code tuple, as a statement](strict-refinement-of-a-weakly-feasible-tuple.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): Theorem 1.2 and the remark after it, p. 31 (not read; unverified).
- H. Cohn and Y. Zhao, ["Sphere packing bounds via spherical codes"](https://arxiv.org/abs/1212.5966), *Duke Mathematical Journal* 163 (2014), 1965–2002: abstract, read 9 December 2026.
- [Claimed statement: `main_general`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L266-L273) (not read; unverified)
- One of the sources given here is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read, so we have not checked the statement against it.
