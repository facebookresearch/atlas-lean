# Mixed Gaussian moments of smoothed and exact projection densities

Use the unit sphere of $\mathbb R^d$ with normalized surface probability $\sigma_d$. For an array $G$ of $k$ rows write $Gs=(\langle G_i,s\rangle)_i$. For a finite sphere measure $\rho$ and $\delta>0$, use the closed-coordinate-cube average

$$
D_\delta(\rho;G,y)=(2\delta)^{-k}\,\rho\{u: |(Gu)_i-y_i|\le\delta\text{ for every }i\}.
$$

The exact candidate $D_0$ takes the real limit of the real projections of $D_{1/j}$, embeds it into $[0,\infty]$ if the real limit exists, and uses zero otherwise.

There is a single absolute $C>0$ for the following assertions. Let $d,m,r,q$ be natural numbers with $m,r,q\ge1$, $k=m+r<d-1$, and $r\ge q$. Let $\rho$ be a finite sphere measure and $B,D>0$ satisfy both bounds $Bt^k$ and $Dt^{d-1}$ on the $\rho$-mass of every closed ambient ball of radius $t>0$. Take independent blocks $X,Z$ of $m,r$ independent standard Gaussian rows and let $G=(X,Z)$.

For every sphere point $s$ and every $\delta>0$,

$$
\mathbb E_X\!\left[\left(\mathbb E_Z D_\delta(\rho;G,Gs)\right)^q\right]
\ \le\ \left[e^{Cd}B\bigl(1+\max(0,\log(D/B))\bigr)\right]^q.
$$

If $\rho\ll\sigma_d$, there is one measurable set $E$ with $\rho(E)=0$ such that for every $s\notin E$:

- For almost every Gaussian array $G$, $D_\delta(\rho;G,Gs)$ tends to $D_0(\rho;G,Gs)$ as $\delta$ decreases to zero through all positive radii.
- The displayed moment bound holds with $D_0$ in place of $D_\delta$, with the same $C$.
- If $\rho\ne0$, then $0<D_0(\rho;G,Gs)<\infty$ for almost every Gaussian array $G$.

The expectations are nonnegative integrals. The fresh block $Z$ is integrated out with $X$ held fixed, then the result is raised to the $q$th power, and then the shared block $X$ is integrated out.

## Depends on

- [Noiseless Gaussian row and label density models](gaussian-projection-density-model.md)
- [Nonnegative Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Mixed moment of cube-averaged projection densities](models/mixed-projection-moment-prerequisites/smoothed-mixed-moment.md)
- [Positive cube density at a typical projected target](models/mixed-projection-moment-prerequisites/positive-typical-cube-limit.md)
- [Finiteness of the extended cube density at a fixed Gaussian target](models/mixed-projection-moment-prerequisites/finite-extended-cube-density.md)
- [A finite cube-average limit equals the exact density candidate](models/mixed-projection-moment-prerequisites/exact-density-of-finite-cube-limit.md)
- [Passing from reciprocal radii to all positive cube radii](models/mixed-projection-moment-prerequisites/reciprocal-to-positive-radii.md)
- [Transferring a mixed moment to the exact cube density](models/mixed-projection-moment-prerequisites/exact-density-moment-transfer.md)

## Sources

- [`OAI.CurrentProjection.mixedMomentMain`, `Density.lean`, lines 484–519](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L484-L519), with `MixedMomentMain` defined in [`Basic.lean`, lines 53–72](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Basic.lean#L53-L72).
- OpenAI, [*Replacing Gaussian observations in memory-constrained inference*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf), Theorem 3.1, pp. 10–12, Eqs. (8)–(14), and Lemma 2.3 and Eq. (3), p. 7. This is the accompanying preprint.
- [Scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/140.md#L30-L32).
- [Comparator audit record, GaussianReplacement](https://github.com/carlostoledo1891/cert-machine/blob/3865dd2fbba2f8891b35795e980e05fb79b314fb/certs/openai-math-kernel.json).

## Remarks

- [Claimed comparator statement: `GaussianReplacement.lean`, lines 28–68 and 433–434](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.lean#L433-L434).
