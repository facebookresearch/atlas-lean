# Mixed moment of cube-averaged projection densities

Let $d,m,r,q$ be natural numbers, $m,r,q\ge1$, $k=m+r<d-1$, and $r\ge q$. Let $\rho$ be a finite measure on the unit sphere of $\mathbb R^d$. For $B,D>0$, suppose all ambient closed balls of radius $t>0$ have $\rho$-mass at most $Bt^k$ and at most $Dt^{d-1}$. Take independent arrays $X,Z$ of $m,r$ standard Gaussian rows respectively, with independent rows in each block. Let $G=(X,Z)$ denote their concatenation. For every sphere point $s$ and every $\delta>0$,

$$
\mathbb E_X\!\left[\left(\mathbb E_Z D_\delta(\rho;G,Gs)\right)^q\right]
\ \le\ \left[e^{9d}B\bigl(1+\max(0,\log(D/B))\bigr)\right]^q.
$$

Both expectations are nonnegative integrals, with $X$ held fixed in the expectation over $Z$. The smoothing is the normalized mass of the closed coordinate cube, not a Gaussian convolution or a ball average. No absolute-continuity assumption is imposed on $\rho$.

## Depends on

- [Noiseless Gaussian row and label density models](../../gaussian-projection-density-model.md)
- [Nonnegative Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Two-scale inverse-distance integral on the sphere](two-scale-inverse-distance-integral.md)
- [Ambient Gram and ellipsoid estimates](../../ambient-gram-ellipsoid-and-memory-precision.md)
- [Tonelli's theorem for interchanging nonnegative integrals](../../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

Record the shared-row and fresh-row Gaussian estimates and the successive replica integration used by `AmbientGrowth.mixed_kernel_moment`. Retain the same shared block in all $q$ factors and independent fresh integrations.

## Sources

- [`OAI.CurrentProjection.mixed_cube_moment`, `Density.lean`, lines 72–84](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L72-L84).
- OpenAI, [*Replacing Gaussian observations in memory-constrained inference*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf), Theorem 3.1, pp. 10–11, Eqs. (8)–(10) and (14), for the moment with an absolute constant.
