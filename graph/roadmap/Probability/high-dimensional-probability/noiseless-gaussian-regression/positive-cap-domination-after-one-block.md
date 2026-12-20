# Positive cap domination after one Gaussian block

Write $\sigma$ for uniform probability on the sphere in $\mathbb R^d$. A normalized cap is $\sigma$ conditioned on a closed ambient ball of positive radius centered at a unit vector.

One universal $C>0$ works for every $d\ge32$, with $k=\lfloor d/16\rfloor$ and $\alpha=(d-1)/2$. Take a unit center $c$, $0<r\le2$, and a family of measurable nonnegative kernels $K_j(X,y)$ indexed by $0\le j<N$ for any natural $N$, whose pointwise sum is at most one. The array $X$ has $k$ independent standard Gaussian rows in $\mathbb R^d$, and the label at $s$ is $Xs$. Let $U$ be independent of $X$ and uniform in the unit ball of $\mathbb R^k$, and set

$$
p_j=\mathbb E_{X,U} K_j(X,Xc+r(XX^{\mathsf T})^{1/2}U).
$$

Then $\sum_j p_j\le1$. For each $j$, the normalized parent cap on $\overline B(c,r)$ weighted by $s\mapsto\mathbb E_X K_j(X,Xs)$ is dominated as a measure by a nonnegative countable sum of normalized caps. Their centers $c_i$ are unit vectors, their radii satisfy $0<r_i\le r$, and their coefficients satisfy $a_i\ge0$. The scale costs are summable with $\sum_i a_i(r/r_i)^\alpha\le e^{Cd}p_j^{1-1/k}$, and the dominating measure has finite mass. The dictionary contains the parent center and radius and has finitely many indices with $(r/r_i)^\alpha$ at most each given real bound. For every unit $s$ and $0<t\le1/4$, it contains an $i$ with $4rt\le r_i<8rt$ and $\|c_i-s\|\le r_i/2$.

## Depends on

- [Noiseless Gaussian row and label density models](gaussian-projection-density-model.md)

## Proof depends on

Use the [Normalized moment at Gaussian polar frames](normalized-gaussian-polar-moment.md), the cap-volume estimates and a compact positive cap dictionary. Convert the bound for nonnegative tests to measure domination by separation; do not infer a dominating measure merely from a test bound.

## Expansion

Separate the one-block test inequality from the compact weighted dictionary representation, retaining the exact parent cap and the summable radius cost.

## Sources

- OpenAI, [*Projection moments, positive cap domination, and Riesz estimates on the sphere*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Projection-moments-positive-cap-domination-and-Riesz-estimates-on-the-sphere-September-27-2026/paper.pdf), September 27, 2026, §4.2, Proposition 4.1.
- Exact fixed-version formulation: [`PositiveCapDomination`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.lean#L576-L590); solution component [`positive_family_cap_domination`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/CapDomination.lean#L91), assembled in [`OAI.ProjectionMoments.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ProjectionMoments/Main.lean#L14-L26).
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.json). [Public kernel-check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L12697-L12733) for the development at `fd4aeeb2`.
