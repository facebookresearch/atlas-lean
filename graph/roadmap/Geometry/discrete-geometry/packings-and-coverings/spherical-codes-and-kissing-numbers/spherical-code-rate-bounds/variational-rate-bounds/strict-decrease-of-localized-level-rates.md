# Strict decrease of the localized spherical code level rates, as a statement

This is the statement that, for every $0<s<1$ and every natural $r$, the localized level rates decrease strictly,

$$L^{\rm loc}_{r+1}(s)<L^{\rm loc}_r(s),$$

the localized rate at level $r$ being $L_r^{\rm loc}=\mathcal T L_r$ in the notation of the [Sidelnikov localization](sidelnikov-localized-rates.md) page. The source writes $\overline\kappa_r$ for the localization of $\kappa_r$, with arrays indexed from one. The folder indexes from zero, which leaves $\Gamma$ and $\Phi$ unchanged.

This is the other half of the first conjunct of `strict_hierarchy` in the formal development below, where $\mathcal T L_r$ is its `localizedLevelRate r`, the `localizedEnvelope` of `levelRate r` over $[0,s]$.

## Depends on

- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)
- [Sidelnikov localization of spherical code bounds](sidelnikov-localized-rates.md), for the spherical-cap reduction that defines the localized rates.

## Proof depends on

- [Strict decrease of the spherical code level rates, as a statement](strict-decrease-of-level-rates.md)
- The source's proof of Corollary 7.6 gives two steps. First, $\kappa_r$ is lower semicontinuous on $(0,1)$, and at zero $0\le\kappa_r(t)\le\kappa_0(t)\to0$, so the infimum in (12) is attained on $[0,s]$. Second, it is not attained at zero, because as $t\downarrow0$ the rate vanishes faster than the cap term falls: $\kappa_r(t)\le\kappa_0(t)=O(t^2\log(1/t))$ while $\tfrac12\log_2(1-t)=-\tfrac{t}{2\log2}+O(t^2)$. Evaluating the unlocalized strict decrease at the positive minimizing threshold $t\in(0,s]$ gives the statement.
- The cited formal proof takes the same two steps. It has lower semicontinuity of $L_r$ on the closed interval $[0,s]$ (`levelRate_lowerSemicontinuousOn_of_compactifiedCertificateClosure`), and excludes $t=0$ from $L_r(0)=0$ together with $L_r(t)\le L_0(t)\le H(t^2)$ for small $t>0$, where $H(u)=(1+u)\log_2(1+u)-u\log_2u$, playing $H(t^2)$ against the cap term's linear decrease (`exists_positive_localized_minimizer_of_lsc_and_smallEntropy`). It then applies strict decrease on $(0,s]$ (`localizedEnvelope_levelRate_succ_lt_of_lowerSemicontinuous`).

## Expansion

Break the localized case down: state how the localization $\mathcal T$ interacts with a strict inequality between rate functions, and where the infimum over the cap parameter is attained or approached, before combining with the unlocalized strict decrease.

## Remarks

The source's claims beyond the statement above. On the constraint, p. 31, after Theorem 1.2: "the non-strict constraint $2\Gamma_r\ge s$ follows by approximating its equality boundary with parameters satisfying $2\Gamma_r>s$", so that $\kappa_r=L_r$ and $\overline\kappa_r=\mathcal T L_r$. The source is an unrefereed preprint.

## Sources

- OpenAI, [`strict_hierarchy`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean), in `openai/ten-proofs` at revision `94bc0feb`, lines 114336 to 114345 of that file: a complete Lean proof, listed in that revision's `formalization.yaml` with `sorry_count: 0` and axioms `propext`, `Classical.choice` and `Quot.sound`, with the Comparator check configured in [`ComparatorChallenges/B_SphericalCodes.json`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.json), documented in that revision's `ComparatorChallenges/README.md`. Its first conjunct, for $0<s<1$, is `∀ r, levelRate (r+1) s < levelRate r s ∧ localizedLevelRate (r+1) s < localizedLevelRate r s`, whose second half is the statement above.
- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint), as the readable account: §1, Corollary 1.3, p. 31, with the localized rates of (12) and the proof in Corollary 7.6.
