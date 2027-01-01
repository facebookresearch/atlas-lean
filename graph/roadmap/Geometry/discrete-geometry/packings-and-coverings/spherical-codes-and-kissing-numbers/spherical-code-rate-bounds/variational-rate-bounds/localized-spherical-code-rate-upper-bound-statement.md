# Spherical code rate bounded by the localized hierarchy, as a statement

This is the statement that for every $0<s<1$, $R(s)\le L_*^{\rm loc}(s)$, the infimum over all localized interlacing levels. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, in Corollary 1.3, $R_{\rm sph}(s)\le\inf_{r\ge0}\overline\kappa_r(s)$ (p. 31; version of 6 August 2026); the form stated here is a claimed statement of OpenAI's formal development accompanying that work (not read; unverified). The source is a preprint; no published version is listed. The bound follows from Salmon's Theorem 5.4 and Cohn and Zhao's cap inequality, as on the [localization](localization-of-the-hierarchy-bound.md) page, by taking the infimum over the levels.

The bound these results are compared with is Kabatianskii and Levenshtein's of 1978, which the chapter writes $B_{\rm KL}$ (p. 30). Cohn and Zhao state that "the current best upper bound in all sufficiently high dimensions is due to Kabatiansky and Levenshtein in 1978" for sphere packing, and that they "revisit their argument and improve their bound by a constant factor" (*Duke Mathematical Journal*, 2014, abstract).

## Depends on

- [Asymptotic spherical code rate](../spherical-code-maximum-and-rate.md)
- [Sidelnikov localization of spherical code bounds](sidelnikov-localized-rates.md)

## Proof depends on

- [Spherical code rate bounded by the interlacing hierarchy, as a statement](spherical-code-rate-bounded-by-the-hierarchy.md)
- [Localization of the hierarchy bound on the spherical code rate, as a statement](localization-of-the-hierarchy-bound.md)
- Taking the infimum over levels of the localized bounds gives $R(s)\le L_*^{\rm loc}(s)$.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2 (version of 6 August 2026; a preprint): Corollary 1.3, p. 31 (not read; unverified).
- H. Cohn and Y. Zhao, ["Sphere packing bounds via spherical codes"](https://arxiv.org/abs/1212.5966), *Duke Mathematical Journal* 163 (2014), 1965–2002: abstract, read 9 December 2026; §2, (2.3)–(2.5), pp. 4–5 of the arXiv version of 20 December 2013.
- A. Salmon, [*The Rate of the Delsarte Bound for Binary Codes and Spheres*](https://arxiv.org/abs/2610.21263), preprint (13 October 2026): §2, Definitions 2.1 and 2.3, and §5.1, (5.1), Lemma 5.3 and Theorem 5.4.
- OpenAI, formal development accompanying *Ten Advances in Mathematics and Theoretical Computer Science*: claimed statement of the form above (not read; unverified).
- One of the sources given here is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read, so we have not checked the statement against it.
