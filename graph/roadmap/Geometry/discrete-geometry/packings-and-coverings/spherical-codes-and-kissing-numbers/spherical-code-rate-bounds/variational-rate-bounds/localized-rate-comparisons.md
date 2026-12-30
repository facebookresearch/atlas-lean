# Strict comparisons of localized spherical code rates, as a statement

This is the statement that, for every $0<s<1$,

$$L_*^{\rm loc}(s)<L_1^{\rm loc}(s)<L_{\rm row}^{\rm loc}(s)<L_0^{\rm loc}(s)=L_{\rm clsl}^{\rm loc}(s).$$

The last comparison is equality with the classical localized rate, not a strict inequality. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as Corollary 1.3 (p. 31 (not read; unverified); version of 6 August 2026), where the localized rates are written $\overline\kappa$ and $\overline\kappa_0=B_{\rm KL}$; the form stated here is a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), part of `strict_hierarchy`. The source is a preprint; no published version is listed.

The bound these results are compared with is Kabatianskii and Levenshtein's of 1978, which the chapter writes $B_{\rm KL}$ (p. 30). Cohn and Zhao state that "the current best upper bound in all sufficiently high dimensions is due to Kabatiansky and Levenshtein in 1978" for sphere packing, and that they "revisit their argument and improve their bound by a constant factor" (*Duke Mathematical Journal*, 2014, abstract).

## Depends on

- [Sidelnikov localization of spherical code bounds](sidelnikov-localized-rates.md)

## Proof depends on

- [Strict decrease of spherical code hierarchy levels, as a statement](strict-decrease-of-spherical-code-hierarchy-levels.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): Corollary 1.3, p. 31 (not read; unverified).
- H. Cohn and Y. Zhao, ["Sphere packing bounds via spherical codes"](https://arxiv.org/abs/1212.5966), *Duke Mathematical Journal* 163 (2014), 1965–2002: abstract, read 9 December 2026.
- [Claimed statement: `strict_hierarchy`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L275-L284) (not read; unverified)
- One of the sources given here is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read, so we have not checked the statement against it.
