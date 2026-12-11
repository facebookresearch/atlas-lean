# Passing from reciprocal radii to all positive cube radii

For natural numbers $k,d$, a measure $\rho$ on the unit sphere of $\mathbb R^d$, a fixed $k$-row array $G$, a fixed label $y\in\mathbb R^k$, and $L\in[0,\infty]$, suppose

$$
\lim_{j\to\infty}D_{1/j}(\rho;G,y)=L
$$

in the extended nonnegative reals. Then $D_\delta(\rho;G,y)$ tends to the same $L$ as $\delta$ decreases to zero through all positive real radii. The statement includes $L=0$ and $L=\infty$ and does not require $\rho$ to be finite.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Proof depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Sources

- [`OAI.CurrentProjection.tendsto_cube_of_recip_nat`, `Density.lean`, starting at line 161](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L161-L206); the finite-radius comparison is `cubeAverage_scale_upper`, lines 151–159.
