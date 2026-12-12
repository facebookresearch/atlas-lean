# A certified level-two exponent at one half, as a statement

This is the statement that an explicit pair of interlacing arrays at level $2$ certifies an exponent below $0.396605$ at the kissing cutoff. Precisely: let $(a,b)$ be the arrays with

$$
a=(0.090531,\ 0.000565957168637484,\ 0.00000249433171106134),\qquad
b=(0.00693131464159807,\ 0.0000438056170666568),
$$

interlacing at level $r=2$ in the sense of the [interlaced variational objectives](interlaced-spherical-code-objectives.md), with $\Gamma(a,b)$ the cutoff of the pair and $\Phi(a,b)$ its objective, indexed as on that page. Then

$$
\tfrac12<2\Gamma(a,b)\qquad\text{and}\qquad\Phi(a,b)<0.396605<0.39661 .
$$

Both inequalities are strict and the decimals are exact.

It has been claimed in OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), in `MetricCodes.lean`, namespace `MetricCodes.Spherical.HigherHierarchy.Numerics`: the arrays are `kissingAmbient` and `kissingStabilizer`, their interlacing is `kissing_interlacing`, the cutoff inequality is `kissing_spectral_certificate`, in the form $0.00000212<2\Gamma(a,b)-\tfrac12$, and the objective inequality is `kissing_entropy_certificate`, in the form $\Phi(a,b)<0.396605$. The proof of `eventually_kissingNumber_lt_published` in that file uses the three of them. The chapter states a rounded form of the consequence: Remark 1.7 of OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, says that hierarchy level $2$ gives $\tau_n\le2^{(0.39661+o(1))n}$ (p. 33; version of 6 August 2026), which does not by itself give the strict inequality above. The source is a preprint; no published version is listed.

## Depends on

- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md), for the arrays $(a,b)$ at a level, their cutoff $\Gamma$ and their objective $\Phi$.

## Expansion

Break down the two certificates: the numerical values of $\Gamma(a,b)$ and $\Phi(a,b)$ at these arrays are bounded by interval arithmetic over the entries, so the page needs the enclosures of the sums and the exponentials that enter the objective, and the comparison of each enclosure with the stated decimal.

## Sources

- [Claimed statements: `kissingAmbient`, `kissingStabilizer`, `kissing_interlacing`, `kissing_spectral_certificate` and `kissing_entropy_certificate`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean), in the namespace `MetricCodes.Spherical.HigherHierarchy.Numerics`.
- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): Remark 1.7, p. 33, for the rounded exponent.
