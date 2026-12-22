# Elements made invertible by localization

Let $R$ be a commutative ring, $S$ a multiplicative submonoid of $R$, and $A$ a localization of $R$ at $S$. For $x\in R$, the image of $x$ in $A$ is a unit exactly when $x$ lies in the saturation of $S$, meaning it divides some element of $S$ in $R$.

## Idea

If the image of a product is a unit in a commutative ring, the images of both factors are units. Thus replacing the denominator set by its saturation does not change the localization property. Two denominator sets with the same localization map have the same saturation, even when neither contains the other.

## Statements

- [Elements made invertible by localization (`IsLocalization.mem_saturation_iff_isUnit_algebraMap`)](elements-made-invertible-by-localization.md).
- [Localizing at the saturation gives the same localization property](localizing-at-the-saturation.md)
- [A common localization map determines the saturated denominators](recovering-saturation-from-the-localization-map.md)
