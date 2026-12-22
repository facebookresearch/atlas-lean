# Saturating the set of denominators

Let $R$ be a commutative ring with identity, let $S\subseteq R$ contain $1$ and be closed under multiplication, and let its saturation $\operatorname{Sat}(S)$ consist of the elements $x\in R$ with $xy\in S$ for some $y\in R$. If $\iota:R\to A$ exhibits the commutative $R$-algebra $A$ as a localization at $S$, then an element $x\in R$ lies in $\operatorname{Sat}(S)$ exactly when $\iota(x)$ is a unit of $A$.

## Idea

Saturating a denominator set closes it under taking divisors, and the main statement says this is exactly what becomes invertible after localization: if $xy$ is inverted then so is $x$, and conversely. Consequently a localization map does not see the difference between $S$ and its saturation, and two denominator sets with one common localization map have the same saturation. This differs from saturating a submodule, where the set of denominators stays fixed. For the unit criterion in this comparison, see [Elements made invertible by localization](../../elements-made-invertible-by-localization/elements-made-invertible-by-localization.md).

## Statements

- [Which elements of the base ring become units?](which-elements-map-to-units.md)
- [Localizing at the saturation gives the same localization property](localizing-at-the-saturation.md)
- [A common localization map determines the saturated denominators](recovering-saturation-from-the-localization-map.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (3.15) and Exercise (3.17)(1), p. 13, for saturation of a multiplicative subset; Exercise (11.9)(2)–(4), p. 67 (solution p. 196), for the unit and localization comparisons as posed for $S\subseteq T$.
