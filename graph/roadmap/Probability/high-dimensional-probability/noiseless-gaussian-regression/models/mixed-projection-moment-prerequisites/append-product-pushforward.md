# Concatenation pushes the product of two finite powers to the combined power

Let $E$ be a measurable space, $\mu$ a [σ-finite measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md) on $E$, and $m,r$ natural numbers. Write $\mu^{\otimes n}$ for the $n$-fold product measure on $E^n$ with its product σ-algebra, and $\operatorname{app}(X,Z)$ for concatenation of an $m$-tuple and an $r$-tuple, in that order. The pushforward satisfies

$$
\operatorname{app}_*(\mu^{\otimes m}\otimes\mu^{\otimes r})=\mu^{\otimes(m+r)}.
$$

## Depends on

- [Measurable spaces](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [σ-finite measures](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)

## Proof depends on

See the missing product-measure prerequisites below.

## Expansion

Record measurability of concatenation, the preimage of a finite-coordinate rectangle under concatenation, and the uniqueness of the finite product measure from its values on measurable rectangles. These are the prerequisites in `measurable_append` and `map_append_pi`.

## Sources

- [`OAI.CurrentProjection.map_append_pi`, `Density.lean`, lines 99–119](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L99-L119), with `measurable_append` at lines 91–97.
