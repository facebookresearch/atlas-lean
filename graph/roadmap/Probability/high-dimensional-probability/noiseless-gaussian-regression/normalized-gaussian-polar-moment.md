# Normalized moment at Gaussian polar frames

For rows $A=(A_i)$ write $Ax=(\langle A_i,x\rangle)_i$. Use the ball-average lower density $f_\mu(A,y)$, the extended nonnegative lower limit of the ratio of projected closed-ball mass to label-ball volume along radii $1/(j+1)$. All density moments below are nonnegative lower integrals.

Mass control $K,\beta$ means $\mu(\overline B(z,r))\le Kr^\beta$ at all ambient centers and positive radii. For Gaussian rows $X$, let $R_X=(XX^{\mathsf T})^{1/2}$ be the positive semidefinite square root. Use polar rows $R_X^{-1}X$ on the full-row-rank event and the supplied orthonormal frame on its complement. The density version is the label unit-ball volume times $f_\mu$ at the polar rows; the density identity uses scaled unrestricted Lebesgue measure, while the moment uses its unit-ball restriction.

For each $D>0$ there is $C_D>0$ working for $d\ge32$, $k=\lfloor d/16\rfloor$, $\beta=(d-1)/2$, finite mass at most one supported in the closed unit ball and mass control $D^d,\beta$. Assume absolute continuity at almost every Gaussian polar frame. The version $\operatorname{Vol}(B_1)f_\mu(A,y)$ is jointly measurable, is the density against Lebesgue divided by $\operatorname{Vol}(B_1)$ at almost every $X$, and vanishes for $\|y\|>1$ at every $X$. Its integrated $k$th moment under Gaussian $X$ and uniform unit-ball label is at most $e^{C_Ddk}$.

## Depends on

- [Noiseless Gaussian row and label density models](gaussian-projection-density-model.md)

## Proof depends on

Use the [Integrated density moment of Haar projections](integrated-haar-projection-moment.md) and the law of the Gaussian polar frame. The factor of label-ball volume has power $1-1/k$ after taking the $k$th root.

## Sources

- OpenAI, [*Projection moments, positive cap domination, and Riesz estimates on the sphere*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Projection-moments-positive-cap-domination-and-Riesz-estimates-on-the-sphere-September-27-2026/paper.pdf), September 27, 2026, §3.2, Theorem 3.5.
- Exact fixed-version formulation: [`NormalizedUnitBallMoment`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.lean#L534-L552); solution component [`normalized_unitBall_moment`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/BallMoments.lean#L291), assembled in [`OAI.ProjectionMoments.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Main.lean#L14-L26).
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.json). [Public kernel-check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L12697-L12733) for the development at `fd4aeeb2`.
