# A finite cube-average limit equals the exact density candidate

Fix natural numbers $d,k$, a measure $\rho$ on the unit sphere of $\mathbb R^d$, a $k$-row array $G$ and a label $y\in\mathbb R^k$. If the sequence $D_{1/j}(\rho;G,y)$ for $j=1,2,\ldots$ converges in the extended nonnegative reals to $L<\infty$, then the exact cube density candidate $D_0(\rho;G,y)$ equals $L$. The exact candidate takes the real limit of the real projections if it exists and takes zero otherwise. No claim about the value at an infinite limit is made.

## Depends on

- [Noiseless Gaussian row and label density models](../../gaussian-projection-density-model.md)

## Proof depends on

- [Real limit or zero of a convergent sequence](../../real-limit-or-zero-of-tendsto.md)

## Expansion

Record continuity of the extended-nonnegative-real to real projection at a finite limit and recovery of the finite extended value from its real projection. The continuity input is `ENNReal.continuousAt_toReal` at `Density.lean:241–242`; no finiteness assumption on the whole measure is needed.

## Sources

- [`OAI.CurrentProjection.exactDensity_eq_of_tendsto`, `Density.lean`, lines 237–247](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L237-L247).
