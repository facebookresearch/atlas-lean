# The localized hierarchy rate is strictly below the level-one localized rate, as a statement

This is the statement that, for every $0<s<1$,

$$L_*^{\rm loc}(s)<L_1^{\rm loc}(s),\qquad L_*^{\rm loc}(s)=\inf_{r\ge0}L_r^{\rm loc}(s).$$

The source writes $\kappa_r$ for the level rate $L_r$ of the [interlaced objectives](interlaced-spherical-code-objectives.md) page and $\overline\kappa_r$ for its localization $L_r^{\rm loc}$; it writes $\kappa_{\rm row}$ for the one-row rate of its (90) and $\overline\kappa_{\rm row}$ for its cap-optimized version, the $L_{\rm row}^{\rm loc}$ of the [Sidelnikov localization](sidelnikov-localized-rates.md) page, and $H_{\rm sph}$ for $h_S$ and $B_{\rm KL}$ for the classical localized rate $L_{\rm clsl}^{\rm loc}$. Its interlacing arrays are indexed from one and the folder's from zero, which leaves $\Gamma$ and $\Phi$ unchanged. The source's $\kappa_r$ takes the infimum under $2\Gamma_r\ge s$; at a fixed level that equals $L_r$, since a weakly feasible tuple is approximated by strictly feasible ones with nearby $\Phi$ (p. 31, the remark after Theorem 1.2, and the proof of Lemma 7.5). It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as the second relation of the chain at the end of Corollary 1.3, $\inf_{r\ge0}\overline\kappa_r(s)<\overline\kappa_1(s)$ (p. 31; version of 6 August 2026); the form stated here is a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), part of `strict_hierarchy`. The source is a preprint; no published version is listed.

## Depends on

- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)
- [Sidelnikov localization of spherical code bounds](sidelnikov-localized-rates.md)

## Proof depends on

- [Strict decrease of spherical code hierarchy levels, as a statement](strict-decrease-of-spherical-code-hierarchy-levels.md), for $L_2^{\rm loc}(s)<L_1^{\rm loc}(s)$.
- The infimum over all levels is at most its value at level two, $L_*^{\rm loc}(s)\le L_2^{\rm loc}(s)$; together with the strict decrease this gives $L_*^{\rm loc}(s)<L_1^{\rm loc}(s)$.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): §1.2, Corollary 1.3, p. 31, with the strict decrease of the localized level rates proved in Corollary 7.6, p. 64.
- [Claimed statement: `strict_hierarchy`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L275-L284)
