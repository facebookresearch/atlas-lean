# Localization of the hierarchy bound on the spherical code rate, as a statement

This is the statement that, for every $0<s<1$ and every level $r$, the [asymptotic spherical code rate](spherical-code-maximum-and-rate.md) satisfies $R(s)\le L_r^{\rm loc}(s)$, where $L_r^{\rm loc}=\mathcal T L_r$ is the [Sidelnikov localization](sidelnikov-localized-rates.md) of the level rate: restricting a code to a sufficiently populated spherical cap and projecting replaces the threshold $s$ by any $0\le t\le s$ at the exponential cost $\tfrac12\log_2\frac{1-t}{1-s}$. The source writes $\kappa_r$ for the level rate $L_r$ of the [interlaced objectives](interlaced-spherical-code-objectives.md) page, $\overline\kappa_r$ for its localization $L_r^{\rm loc}$, and $R_{\rm sph}$ for the rate $R$; its arrays are indexed from one and the folder's from zero, which leaves $\Gamma$ and $\Phi$ unchanged. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as the spherical-cap reduction (12) applied to the hierarchy. The source is a preprint; no published version is listed.

## Depends on

- [Asymptotic spherical code rate](spherical-code-maximum-and-rate.md)
- [Sidelnikov localization of spherical code bounds](sidelnikov-localized-rates.md)

## Proof depends on

- [Spherical code rate bounded by the interlacing hierarchy, as a statement](spherical-code-rate-bounded-by-the-hierarchy.md)
- Sidelnikov's spherical-slice inequality, which the source cites for the cap reduction and which this graph has no page for.

## Expansion

Break the localization down: state the spherical-slice inequality and the cap-and-project argument, then the exponential cost it incurs, before applying it to each level of the hierarchy.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): §1, the spherical-cap reduction described before (10) and the identity (12) for $\overline\kappa_r$, pp. 30–31.
