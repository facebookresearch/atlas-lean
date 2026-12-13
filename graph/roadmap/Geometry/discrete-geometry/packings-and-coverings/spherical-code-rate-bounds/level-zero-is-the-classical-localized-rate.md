# Level zero is the classical localized rate, as a statement

This is the statement that, for every $0<s<1$,

$$L_0^{\rm loc}(s)=L_{\rm clsl}^{\rm loc}(s),$$

the localization $L_0^{\rm loc}=\mathcal TL_0$ of the level-zero rate being equal to the classical localized rate, the localization of $t\mapsto h_S\bigl((1/\sqrt{1-t^2}-1)/2\bigr)$. The source writes $\kappa_r$ for the level rate $L_r$ of the [interlaced objectives](interlaced-spherical-code-objectives.md) page and $\overline\kappa_r$ for its localization $L_r^{\rm loc}$; it writes $\kappa_{\rm row}$ for the one-row rate of its (90) and $\overline\kappa_{\rm row}$ for its cap-optimized version, the $L_{\rm row}^{\rm loc}$ of the [Sidelnikov localization](sidelnikov-localized-rates.md) page, and $H_{\rm sph}$ for $h_S$ and $B_{\rm KL}$ for the classical localized rate $L_{\rm clsl}^{\rm loc}$. Its interlacing arrays are indexed from one and the folder's from zero, which leaves $\Gamma$ and $\Phi$ unchanged. The source's $\kappa_r$ takes the infimum under $2\Gamma_r\ge s$; at a fixed level that equals $L_r$, since a weakly feasible tuple is approximated by strictly feasible ones with nearby $\Phi$ (p. 31, the remark after Theorem 1.2, and the proof of Lemma 7.5). It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as the last relation of the chain at the end of Corollary 1.3, $\overline\kappa_0(s)=B_{\rm KL}(s)$, the level-zero case of the construction of Kabatianskii and Levenshtein [KL78] (p. 31; version of 6 August 2026); the form stated here is a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), part of `strict_hierarchy`. The source is a preprint; no published version is listed.

## Depends on

- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)
- [Sidelnikov localization of spherical code bounds](sidelnikov-localized-rates.md)

## Proof depends on

- At level zero the array is a single coordinate $a\ge0$, with $\Gamma(a)=\sqrt{q(a)}/(1+2a)$ and $\Phi(a)=h_S(a)$ (§7.2, p. 61).
- The spectral condition $s<2\Gamma(a)$ holds exactly when $a>a_0(s)$, where $a_0(s)=\bigl(1/\sqrt{1-s^2}-1\bigr)/2$, since $2\Gamma(a)=\sqrt{1-(1+2a)^{-2}}$ is increasing in $a$; and $h_S$ is increasing and continuous, so the infimum of $h_S$ over $a>a_0(t)$ is $h_S(a_0(t))$. So $L_0(t)=h_S(a_0(t))$ for every $0<t<1$, the direct whole-sphere Kabatianskii–Levenshtein exponent (§7.2, p. 61, and (10), p. 30).
- Localization is applied to both sides, with $L_0(0)=0=h_S(a_0(0))$ at the endpoint $t=0$, which the localization interval includes.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): §1.2, the display (10) and the sentence after Theorem 1.2 and Corollary 1.3, pp. 30–31; §7.2, p. 61.
- [Claimed statement: `strict_hierarchy`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L275-L284)
