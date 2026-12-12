# A certified level-two exponent at one half, as a statement

This is the statement that the level-two localized hierarchy certifies an exponent strictly below $0.39661$ at the kissing cutoff. Precisely: there are interlacing arrays $(a,b)$ at level $r=2$, in the sense of the [interlaced variational objectives](interlaced-spherical-code-objectives.md), with

$$
\tfrac12<2\Gamma(a,b)\qquad\text{and}\qquad \Phi(a,b)<0.39661 ,
$$

where $\Gamma(a,b)$ is the cutoff of the tuple and $\Phi(a,b)$ its objective, in the notation of that page, and the arrays are indexed as there, by the level $r$. Both inequalities are strict, and the decimal is exact.

It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, in Remark 1.7, that hierarchy level $2$ gives $\tau_n\le2^{(0.39661+o(1))n}$ (p. 33; version of 6 August 2026), which is the value of the objective of such a tuple, rounded to five places. The strict form stated here, which is what an unscaled bound with that decimal needs, is derived; the source states the rounded exponent, not the strict inequality. The existence of the arrays rests on a numerical optimization whose value is certified by rigorous enclosures, as in OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), behind `MetricCodes.Spherical.HigherHierarchy.NumericalMaximum.eventually_kissingNumber_lt_published`. The source is a preprint; no published version is listed.

## Depends on

- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md), for the arrays $(a,b)$ at a level, their cutoff $\Gamma$ and their objective $\Phi$.
- [Sidelnikov localization of spherical code bounds](sidelnikov-localized-rates.md), for the localized hierarchy whose level two this is.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): Remark 1.7, p. 33.
- [Claimed statement: `eventually_kissingNumber_lt_published`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L288-L292), whose proof supplies the certified arrays.
