# All-radii projection moment for weighted sphere measure

For rows $A=(A_i)$ write $Ax=(\langle A_i,x\rangle)_i$. Use the ball-average lower density $f_\mu(A,y)$, the extended nonnegative lower limit of the ratio of projected closed-ball mass to label-ball volume along radii $1/(j+1)$. All density moments below are nonnegative lower integrals.

Mass control $K,\beta$ means $\mu(\overline B(z,r))\le Kr^\beta$ at all ambient centers and positive radii. The Haar law of an orthonormal $k$-frame is the image of a supplied orthonormal frame under uniform orthogonal rotation. Write $\sigma$ for uniform probability on the unit sphere in $\mathbb R^d$. The function $h$ is measurable and takes values in $[0,1]$.

One $C\ge1$ works for $d\ge16$, $k=\lfloor d/4\rfloor$, $\beta=d-1-k$, a measurable weight $0\le h\le1$ such that $h\sigma$ has mass control $K,\beta$ with $K\ge0$, and every ambient center $z$ and radius $R>0$. For $\mu=(h\sigma)|_{\overline B(z,R)}$, $f_\mu$ is jointly measurable, represents its projected density at every orthonormal frame and is zero for $\|y-Az\|>R$. The integrated moment satisfies

$$
\left(\int \int f_\mu(A,y)^k\,dy\,d\operatorname{Haar}(A)\right)^{1/k}
\le C^d(C\sqrt d)^{k-1} K R^{\beta-k+1}.
$$

## Depends on

- [Noiseless Gaussian row and label density models](gaussian-projection-density-model.md)

## Proof depends on

Use the [Integrated density moment of Haar projections](integrated-haar-projection-moment.md) and absolute continuity of every orthonormal projection of sphere probability. Restriction and a bounded weight preserve this absolute continuity.

## Sources

- OpenAI, [*Projection moments, positive cap domination, and Riesz estimates on the sphere*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Projection-moments-positive-cap-domination-and-Riesz-estimates-on-the-sphere-September-27-2026/paper.pdf), September 27, 2026, §3.2, Corollary 3.4.
- Exact fixed-version formulation: [`AllRadiiSphereMoment`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.lean#L554-L574); solution component [`all_radii_sphere_moment`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/BallMoments.lean#L194), assembled in [`OAI.ProjectionMoments.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Main.lean#L14-L26).
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.json). [Public kernel-check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L12697-L12733) for the development at `fd4aeeb2`.
