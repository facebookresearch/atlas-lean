# Almost-everywhere statements under concatenation of finite product arrays

Let $E$ be a measurable space, $\mu$ a [σ-finite measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md) on $E$, and $m,r$ natural numbers. Write $\mu^{\otimes n}$ for the $n$-fold product measure on $E^n$ with its product σ-algebra, and $\operatorname{app}(X,Z)$ for concatenation of an $m$-tuple and an $r$-tuple, in that order. Let $P$ be a predicate on $E^{m+r}$ whose truth set is measurable. Then

$$
\bigl(\mu^{\otimes(m+r)}\text{-a.e. }G,\ P(G)\bigr)
\quad\Longleftrightarrow\quad
\bigl(\mu^{\otimes m}\text{-a.e. }X,\ \mu^{\otimes r}\text{-a.e. }Z,\ P(\operatorname{app}(X,Z))\bigr).
$$

## Depends on

- [Measurable spaces](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [σ-finite measures](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)

## Proof depends on

- [Concatenation pushes the product of two finite powers to the combined power](append-product-pushforward.md)

## Expansion

Record a.e. transport along a measurable pushforward and the equivalence between an a.e. assertion for the product measure and successive a.e. assertions for its factors, with the measurable truth set as hypothesis.

## Sources

- [`OAI.CurrentProjection.ae_pi_append`, `Density.lean`, lines 121–127](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L121-L127).
