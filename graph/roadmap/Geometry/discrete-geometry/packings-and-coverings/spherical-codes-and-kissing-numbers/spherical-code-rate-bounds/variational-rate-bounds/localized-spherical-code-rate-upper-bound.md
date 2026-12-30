# Spherical code rate bounded by the localized hierarchy, as a statement

This is the statement that for every $0<s<1$, $R(s)\le L_*^{\rm loc}(s)$, the infimum over all localized interlacing levels. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, in Corollary 1.3, $R_{\rm sph}(s)\le\inf_{r\ge0}\overline\kappa_r(s)$ (p. 31 (not read; unverified); version of 6 August 2026); the form stated here is a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), part of `strict_hierarchy`. The source is a preprint; no published version is listed.

The bound these results are compared with is Kabatianskii and Levenshtein's of 1978, which the chapter writes $B_{\rm KL}$ (p. 30). Cohn and Zhao state that "the current best upper bound in all sufficiently high dimensions is due to Kabatiansky and Levenshtein in 1978" for sphere packing, and that they "revisit their argument and improve their bound by a constant factor" (*Duke Mathematical Journal*, 2014, abstract).

## Depends on

- [Asymptotic spherical code rate](../spherical-code-maximum-and-rate.md)
- [Sidelnikov localization of spherical code bounds](sidelnikov-localized-rates.md)

## Proof depends on

- [Eventual spherical code bound from a feasible interlacing, as a statement](eventual-code-bound-from-a-feasible-interlacing.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): Corollary 1.3, p. 31 (not read; unverified).
- H. Cohn and Y. Zhao, ["Sphere packing bounds via spherical codes"](https://arxiv.org/abs/1212.5966), *Duke Mathematical Journal* 163 (2014), 1965–2002: abstract, read 9 December 2026.
- [Claimed statement: `strict_hierarchy`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L275-L284) (not read; unverified)
- One of the sources given here is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read, so we have not checked the statement against it.
