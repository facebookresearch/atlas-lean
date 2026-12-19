# All-radii mass control after one Gaussian block

Write $\sigma$ for uniform probability on the sphere in $\mathbb R^d$. A measure $\mu$ has mass control $K,\beta$ if $\mu(\overline B(z,r))\le Kr^\beta$ at every ambient center $z$ and positive radius $r$.

One universal $C\ge1$ works for every $d\ge16$, with $k=\lfloor d/4\rfloor$ and $\beta=d-1-k$. For any natural $N$, take measurable weights $0\le f_j\le1$ indexed by $0\le j<N$, each with $f_j\sigma$ of mass control $K,\beta$ for the same $K\ge0$. Let $X$ have $k$ independent standard Gaussian rows in $\mathbb R^d$, with labels $Xs$. Take measurable nonnegative weights $Q_j$ of an array and label vector with $\sum_j Q_j\le1$ pointwise. The measure with sphere density $s\mapsto\mathbb E_X\sum_j Q_j(X,Xs) f_j(s)$ then has mass control $C^dN^{1/k}K,\beta$.

## Depends on

- [Noiseless Gaussian row and label density models](gaussian-projection-density-model.md)

## Proof depends on

Use the [All-radii projection moment for weighted sphere measure](all-radii-spherical-projection-moment.md) and independence of the Gaussian radial factor and the Haar frame. Average the full radial dependence of the routing rule before applying Hölder.

## Sources

- OpenAI, [*Projection moments, positive cap domination, and Riesz estimates on the sphere*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Projection-moments-positive-cap-domination-and-Riesz-estimates-on-the-sphere-September-27-2026/paper.pdf), September 27, 2026, §3.3, Proposition 3.7.
- Exact fixed-version formulation: [`AllRadiiBlockBound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.lean#L610-L621); solution component [`one_block_all_radii`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/AllRadii.lean#L138), assembled in [`OAI.ProjectionMoments.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Main.lean#L14-L26).
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.json). [Public kernel-check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L12697-L12733) for the development at `fd4aeeb2`.
