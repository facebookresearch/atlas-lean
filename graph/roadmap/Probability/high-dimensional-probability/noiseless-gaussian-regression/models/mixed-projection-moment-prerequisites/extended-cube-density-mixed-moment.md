# Mixed moment of the extended cube density

Let $d,m,r,q$ be natural numbers with $m,r,q\ge1$, $k=m+r<d-1$, and $r\ge q$. Let $\rho$ be a finite measure on the unit sphere of $\mathbb R^d$. For $B,D>0$, suppose every ambient closed ball of radius $t>0$ has $\rho$-mass at most $Bt^k$ and at most $Dt^{d-1}$. Take independent standard Gaussian row blocks $X,Z$ of sizes $m,r$, respectively, and put $G=(X,Z)$. For every fixed sphere point $s$,

$$
\mathbb E_X\!\left[\left(\mathbb E_Z D_*(\rho;G,Gs)\right)^q\right]
\ \le\ \left[e^{9d}B\bigl(1+\max(0,\log(D/B))\bigr)\right]^q.
$$

Here $D_*$ is the extended lower limit of the reciprocal-radius cube averages, and both expectations are nonnegative integrals. This uniform estimate does not require absolute continuity and is not a bound for the real-limit-or-zero version $D_0$.

## Depends on

- [Lower limit of the reciprocal-radius cube averages](extended-cube-density.md)
- [Noiseless Gaussian row and label density models](../../gaussian-projection-density-model.md)
- [Nonnegative Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Mixed moment of cube-averaged projection densities](smoothed-mixed-moment.md)
- [Fatou's lemma](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)

## Sources

- [`OAI.CurrentProjection.extended_mixed_moment`, `Density.lean`, lines 401–421](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L401-L421), using `mixed_liminf_moment_le`, starting at line 331.
