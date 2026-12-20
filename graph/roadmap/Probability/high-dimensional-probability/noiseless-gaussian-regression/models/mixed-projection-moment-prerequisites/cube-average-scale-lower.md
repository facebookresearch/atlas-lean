# Lower scaling bound for the cube average

Let $d,k$ be natural numbers, $\rho$ a measure on the unit sphere of $\mathbb R^d$, $G$ a $k$-row array, and $y\in\mathbb R^k$. Let $a,b\in\mathbb R$ satisfy $0<a\le b$. Write $D_\delta(\rho;G,y)$ for the closed coordinate cube average. Then, in the extended nonnegative reals,

$$
(a/b)^k D_a(\rho;G,y)\le D_b(\rho;G,y).
$$

## Depends on

- [Noiseless Gaussian row and label density models](../../gaussian-projection-density-model.md)

## Proof depends on

- [Monotonicity of measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)

## Sources

- [`OAI.CurrentProjection.cubeAverage_scale_lower`, `Density.lean`, lines 141–149](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L141-L149).
