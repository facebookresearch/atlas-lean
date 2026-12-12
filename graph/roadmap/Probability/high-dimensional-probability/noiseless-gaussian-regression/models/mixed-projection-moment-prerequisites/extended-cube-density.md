# Lower limit of the reciprocal-radius cube averages

For natural numbers $d,k$, take a measure $\rho$ on the unit sphere of $\mathbb R^d$, an array $G$ of $k$ real rows, and a label $y\in\mathbb R^k$. If $D_\delta(\rho;G,y)$ is the closed-cube average, its extended cube density is

$$
D_*(\rho;G,y)=\liminf_{j\to\infty} D_{1/j}(\rho;G,y) \quad\text{in }[0,\infty].
$$

Index the displayed sequence by positive integers $j=1,2,\ldots$. The lower limit uses the extended values themselves, not the real projections used in the real-limit-or-zero definition of $D_0$.

## Depends on

- [Noiseless Gaussian row and label density models](../../gaussian-projection-density-model.md)

## Proof depends on

None. This page gives a definition.

## Sources

- [`OAI.CurrentProjection.extendedCubeDensity`, `Density.lean`, lines 224–226](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L224-L226).
