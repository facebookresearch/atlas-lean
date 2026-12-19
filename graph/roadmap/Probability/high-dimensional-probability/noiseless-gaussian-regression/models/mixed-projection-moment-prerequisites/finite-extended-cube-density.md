# Finiteness of the extended cube density at a fixed Gaussian target

Let $d,m,r,q$ be natural numbers with $m,r,q\ge1$, $k=m+r<d-1$, and $r\ge q$. Let $\rho$ be a finite measure on the unit sphere of $\mathbb R^d$ and $B,D>0$. Suppose every ambient closed ball of radius $t>0$ has $\rho$-mass at most $Bt^k$ and at most $Dt^{d-1}$. Fix a sphere point $s$ and draw an array $G$ of $k$ independent standard Gaussian rows. Then

$$
D_*(\rho;G,Gs)<\infty
$$

for almost every $G$. This assertion is for every fixed $s$, without assuming $\rho$ is absolutely continuous. It does not assert positivity at every fixed $s$.

## Depends on

- [Noiseless Gaussian row and label density models](../../gaussian-projection-density-model.md)
- [Lower limit of the reciprocal-radius cube averages](extended-cube-density.md)

## Proof depends on

- [Mixed moment of the extended cube density](extended-cube-density-mixed-moment.md)
- [Almost-everywhere statements under concatenation of finite product arrays](append-product-almost-everywhere.md)

## Expansion

Record joint measurability of the fixed-target extended cube average under concatenation. Record a.e. finiteness from a finite nonnegative integral for the outer integrand and for each applicable inner section. The power in the outer integral has positive exponent, so the inner integral must be finite on that a.e. set.

## Sources

- [`OAI.CurrentProjection.extended_ae_finite`, `Density.lean`, lines 423–449](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L423-L449).
