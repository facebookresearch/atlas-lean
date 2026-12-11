# Gaussian projection density at every fixed offset

For rows $A=(A_i)$ write $Ax=(\langle A_i,x\rangle)_i$. Use the ball-average lower density $f_\mu(A,y)$, the extended nonnegative lower limit of the ratio of projected closed-ball mass to label-ball volume along radii $1/(j+1)$. All density moments below are nonnegative lower integrals.

Write $\sigma$ for uniform probability on the unit sphere in $\mathbb R^d$. The function $h$ is measurable and takes values in $[0,1]$. A Gaussian array has independent standard Gaussian rows, and its exact labels at $s$ are $Xs$.

One $C\ge1$ works for $d\ge16$, $k=\lfloor d/8\rfloor$, $\alpha=d/2$, $\mu=(h\sigma)|_F$, where $F\subseteq\overline B(z,R)$ is measurable, $R>0$. Then the ambient potential $P_\alpha(h)=\sup_{a\in\mathbb R^d}\int h(s)\|s-a\|^{-\alpha}\,d\sigma$ is finite. The Gaussian array $X$ has $k$ rows. The lower density is measurable and gives the correct label pushforward for each full-rank array. For every fixed label offset $b$, $[\mathbb E_X f_\mu(X,Xz+b)^k]^{1/k}\le C^dP_\alpha(h)R^{\alpha-k}$. It is zero whenever $\|y-Az\|>\|A\|_{2\to2}R$, for every array.

## Depends on

- [Noiseless Gaussian row and label density models](gaussian-projection-density-model.md)

## Proof depends on

Use the inverse Gram moment for points anchored at $z$, a Gaussian row density bound uniform in the fixed offset, and Fatou on that offset graph. A product almost-everywhere density norm alone does not bound an offset evaluation.

## Expansion

Separate the pointwise support condition, full-rank density identity, and uniform fixed-offset moment.

## Sources

- OpenAI, [*Projection moments, positive cap domination, and Riesz estimates on the sphere*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Projection-moments-positive-cap-domination-and-Riesz-estimates-on-the-sphere-September-27-2026/paper.pdf), September 27, 2026, §§5.1–5.2, Lemmas 5.1 and 5.3.
- Exact fixed-version formulation: [`DeterministicOffsetDensity`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.lean#L592-L608); solution component [`riesz_deterministic_offsets`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/BallMoments.lean#L135), assembled in [`OAI.ProjectionMoments.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Main.lean#L14-L26).
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.json). [Public kernel-check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L12697-L12733) for the development at `fd4aeeb2`.
