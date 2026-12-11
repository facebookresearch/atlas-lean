# Integrated density moment of Haar projections

For rows $A=(A_i)$ write $Ax=(\langle A_i,x\rangle)_i$. Use the ball-average lower density $f_\mu(A,y)$, the extended nonnegative lower limit of the ratio of projected closed-ball mass to label-ball volume along radii $1/(j+1)$. All density moments below are nonnegative lower integrals.

Mass control $K,\beta$ means $\mu(\overline B(z,r))\le Kr^\beta$ at all ambient centers and positive radii. The Haar law of an orthonormal $k$-frame is the image of a supplied orthonormal frame under uniform orthogonal rotation. Write $\sigma$ for uniform sphere probability.

One $C\ge1$ works for $k\ge1,q\ge2,k+q\le d$, $0<\beta\le d$, $1\le\beta-k-(q-2)$, $K\ge0$, $R>0$, and any finite measure of mass control $K,\beta$ supported in $\overline B(z,R)$. If its pushforward is absolutely continuous by Lebesgue measure for Haar-almost every frame, then $f_\mu$ is jointly measurable, is its density for almost every frame, and is zero at every orthonormal frame and label with $\|y-Az\|>R$. The $q$th moment integrated over frames and Lebesgue labels, raised to $1/q$, is at most $C^d(C\sqrt d)^{k(1-1/q)}KR^{\beta-k(1-1/q)}$.

## Depends on

- [Noiseless Gaussian row and label density models](gaussian-projection-density-model.md)

## Proof depends on

Use the frame determinant density and the inverse affine-height estimate for measures with ball growth. Control the moments of the ball-smoothed densities before applying differentiation and Fatou.

## Expansion

Separate the projected-frame density and Jacobian, affine-tube inverse distances, and the jointly measurable lower-density limit.

## Sources

- OpenAI, [*Projection moments, positive cap domination, and Riesz estimates on the sphere*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Projection-moments-positive-cap-domination-and-Riesz-estimates-on-the-sphere-September-27-2026/paper.pdf), September 27, 2026, §3.2, Theorem 3.3.
- Exact fixed-version formulation: [`IntegratedFrameMoment`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.lean#L514-L532); solution component [`integrated_frame_moment`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/FrameMoments.lean#L270), assembled in [`OAI.ProjectionMoments.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Main.lean#L14-L26).
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.json). [Public kernel-check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L12697-L12733) for the development at `fd4aeeb2`.
