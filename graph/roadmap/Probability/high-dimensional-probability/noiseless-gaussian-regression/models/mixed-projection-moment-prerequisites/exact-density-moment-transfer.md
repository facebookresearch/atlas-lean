# Transferring a mixed moment to the exact cube density

Let $d,m,r,q$ be natural numbers with $m,r,q\ge1$, $k=m+r<d-1$, and $r\ge q$. Let $\rho$ be a finite measure on the unit sphere of $\mathbb R^d$ with $B,D>0$ such that every ambient closed ball of radius $t>0$ has $\rho$-mass at most $Bt^k$ and at most $Dt^{d-1}$. Fix a sphere point $s$. Suppose that

$$
D_0(\rho;G,Gs)=D_*(\rho;G,Gs)
$$

for almost every $G$ under the law of $k$ independent standard Gaussian rows. Then, for independent row blocks $X,Z$ of sizes $m,r$ and $G=(X,Z)$,

$$
\mathbb E_X\!\left[\left(\mathbb E_Z D_0(\rho;G,Gs)\right)^q\right]
\ \le\ \left[e^{9d}B\bigl(1+\max(0,\log(D/B))\bigr)\right]^q.
$$

The premise is about the evaluation at a fixed target $s$ and the law of the array. It is not merely equality for Lebesgue-almost every label. No absolute-continuity hypothesis is needed in addition to this premise.

## Depends on

- [Noiseless Gaussian row and label density models](../../gaussian-projection-density-model.md)
- [Lower limit of the reciprocal-radius cube averages](extended-cube-density.md)
- [Nonnegative Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Mixed moment of the extended cube density](extended-cube-density-mixed-moment.md)
- [Almost-everywhere statements under concatenation of finite product arrays](append-product-almost-everywhere.md)

## Expansion

Record joint measurability of the exact and extended densities at the fixed target and a.e. congruence of the two successive nonnegative integrals. The input equality is a.e. under the combined row law; the needed section-wise equality is the one for the independent row blocks.

## Sources

- [`OAI.CurrentProjection.exact_mixed_moment_of_ae`, `Density.lean`, lines 462–481](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L462-L481).
