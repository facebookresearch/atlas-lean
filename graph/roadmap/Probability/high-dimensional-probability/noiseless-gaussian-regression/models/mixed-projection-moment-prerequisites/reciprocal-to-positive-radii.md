# Passing from reciprocal radii to all positive cube radii

For natural numbers $k,d$, a measure $\rho$ on the unit sphere of $\mathbb R^d$, a fixed $k$-row array $G$, a fixed label $y\in\mathbb R^k$, and $L\in[0,\infty]$, suppose, along positive integers $j$,

$$
\lim_{j\to\infty}D_{1/j}(\rho;G,y)=L
$$

in the extended nonnegative reals. Then $D_\delta(\rho;G,y)$ tends to the same $L$ as $\delta$ decreases to zero through all positive real radii. The statement includes $L=0$ and $L=\infty$ and does not require $\rho$ to be finite.

## Depends on

- [Noiseless Gaussian row and label density models](../../gaussian-projection-density-model.md)

## Proof depends on

- [Lower scaling bound for the cube average](cube-average-scale-lower.md)
- [Upper scaling bound for the cube average](cube-average-scale-upper.md)

## Expansion

Record divergence of the floor indices, convergence of both floor-to-argument ratios to one, and the extended-nonnegative-real squeeze with rescaled cube averages. Record transport back to radii tending to zero from above. The squeeze must retain the infinite-limit case.

## Sources

- [`OAI.CurrentProjection.tendsto_cube_of_recip_nat`, `Density.lean`, lines 161–206](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L161-L206), using both [`OAI.CurrentProjection.cubeAverage_scale_lower`, `Density.lean`, lines 141–149](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L141-L149) and [`OAI.CurrentProjection.cubeAverage_scale_upper`, `Density.lean`, lines 151–159](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L151-L159) at lines 196 and 203, respectively.
