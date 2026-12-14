# Strict decrease of the localized spherical code level rates, as a statement

This is the statement that, for every $0<s<1$ and every natural $r$, the localized level rates decrease strictly,

$$L^{\rm loc}_{r+1}(s)<L^{\rm loc}_r(s),$$

the localized rate at level $r$ being $L_r^{\rm loc}=\mathcal T L_r$ in the notation of the [Sidelnikov localization](sidelnikov-localized-rates.md) page. The source writes $\overline\kappa_r$ for the localization of $\kappa_r$, and $\overline\kappa_r=\mathcal T L_r$ once $\kappa_r=L_r$, which the source's remark that "the non-strict constraint $2\Gamma_r\ge s$ follows by approximating its equality boundary with parameters satisfying $2\Gamma_r>s$" gives (p. 31, after Theorem 1.2). The source's interlacing arrays are indexed from one and the folder's from zero, which leaves $\Gamma$ and $\Phi$ unchanged.

This is the other half of the first conjunct of `strict_hierarchy` in the formal development below, where $\mathcal T L_r$ is its `localizedLevelRate r`, the `localizedEnvelope` of `levelRate r` over $[0,s]$.

## Depends on

- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)
- [Sidelnikov localization of spherical code bounds](sidelnikov-localized-rates.md), for the spherical-cap reduction that defines the localized rates.

## Proof depends on

- [Strict decrease of the spherical code level rates, as a statement](strict-decrease-of-level-rates.md)
- The source's proof of Corollary 7.6 argues that $L_r$ is lower semicontinuous on $(0,1)$ and that the infimum defining $\mathcal T L_r(s)$ is attained at some $t\in(0,s]$, where the unlocalized strict decrease applies.

## Expansion

Break the localized case down: state how the localization $\mathcal T$ interacts with a strict inequality between rate functions, and where the infimum over the cap parameter is attained or approached, before combining with the unlocalized strict decrease.

## Sources

- OpenAI, [`strict_hierarchy`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean), in `openai/ten-proofs` at revision `94bc0feb`, lines 114336 to 114345 of that file: a complete Lean proof, listed in that revision's `formalization.yaml` with `sorry_count: 0` and axioms `propext`, `Classical.choice` and `Quot.sound`, with the Comparator check configured in [`ComparatorChallenges/B_SphericalCodes.json`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.json), documented in that revision's `ComparatorChallenges/README.md`. Its first conjunct, for $0<s<1$, is `∀ r, levelRate (r+1) s < levelRate r s ∧ localizedLevelRate (r+1) s < localizedLevelRate r s`, whose second half is the statement above.
- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint), as the readable account: §1, Corollary 1.3, p. 31, with the localized rates of (12) and the proof in Corollary 7.6.
