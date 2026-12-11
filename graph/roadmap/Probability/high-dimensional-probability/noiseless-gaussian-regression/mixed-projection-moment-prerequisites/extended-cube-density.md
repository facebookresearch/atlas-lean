# Lower limit of the reciprocal-radius cube averages

For natural numbers $d,k$, take a measure $\rho$ on the unit sphere of $\mathbb R^d$, an array $G$ of $k$ real rows, and a label $y\in\mathbb R^k$. If $D_\delta(\rho;G,y)$ is the closed-cube average, its extended cube density is

$$
D_*(\rho;G,y)=\liminf_{j\to\infty} D_{1/j}(\rho;G,y) \quad\text{in }[0,\infty].
$$

The reciprocal radii are indexed by natural numbers, with the irrelevant initial index $j=0$ totalized by $1/0=0$. This definition uses the extended values themselves, not their real projections. It is not the totalized real-limit candidate $D_0$; at a divergent sequence or an infinite limit the two conventions can give different values.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Proof depends on

None. This page gives a definition.

## Sources

- [`OAI.CurrentProjection.extendedCubeDensity`, `Density.lean`, lines 224–226](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L224-L226).
