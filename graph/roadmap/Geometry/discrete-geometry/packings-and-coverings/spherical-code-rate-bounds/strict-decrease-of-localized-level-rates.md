# Strict decrease of the localized spherical code level rates, as a statement

This is the statement that, for every $0<s<1$ and every natural $r$, the localized level rates decrease strictly,

$$L^{\rm loc}_{r+1}(s)<L^{\rm loc}_r(s),$$

the localized rate at level $r$ being $L_r^{\rm loc}=\mathcal T L_r$ in the notation of the [Sidelnikov localization](sidelnikov-localized-rates.md) page. The source writes $\overline\kappa_r$ for the localization of $\kappa_r$, and $\overline\kappa_r=\mathcal T L_r$ once $\kappa_r=L_r$, which holds because a weakly feasible tuple is approximated by strictly feasible ones with nearby $\Phi$ (p. 31, the remark after Theorem 1.2, and the proof of Lemma 7.5). Its interlacing arrays are indexed from one and the folder's from zero, which leaves $\Gamma$ and $\Phi$ unchanged. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as the second inequality of the first display of Corollary 1.3, proved there in Corollary 7.6. The source is a preprint; no published version is listed.

## Depends on

- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)
- [Sidelnikov localization of spherical code bounds](sidelnikov-localized-rates.md), for the spherical-cap reduction that defines the localized rates.

## Proof depends on

- [Strict decrease of the spherical code level rates, as a statement](strict-decrease-of-level-rates.md)
- $\kappa_r$ is lower semicontinuous on $(0,1)$ and the infimum defining $L_r^{\rm loc}(s)$ is attained at some $t\in(0,s]$, which is how the source passes the strict inequality through the localization (proof of Corollary 7.6); this graph has no page for that step.

## Expansion

Break the localized case down: state how the localization $\mathcal T$ interacts with a strict inequality between rate functions, and where the infimum over the cap parameter is attained or approached, before combining with the unlocalized strict decrease.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): §1, Corollary 1.3, p. 31, with the localized rates of (12) and the proof in Corollary 7.6.
