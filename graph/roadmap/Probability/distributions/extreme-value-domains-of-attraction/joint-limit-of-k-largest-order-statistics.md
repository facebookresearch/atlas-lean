# Joint limit law of the k largest order statistics

When the sample maximum has a nondegenerate limit, the k largest order statistics, with the same normalization, converge jointly to a transformed set of Poisson arrival times.

**Theorem.** Let $X_1,X_2,\dots$ be independent with common distribution function $F$, and let $M_n^{(1)}\ge M_n^{(2)}\ge\dots\ge M_n^{(n)}$ be the order statistics of $X_1,\dots,X_n$. Suppose there are $a_n>0$ and $b_n\in\mathbb{R}$ with $P(M_n^{(1)}\le a_nx+b_n)\to G(x)$ for every $x$, where $G$ is a nondegenerate distribution function. Then for each fixed $k\ge1$ and every $x$ with $G(x)>0$,

$$
P\big(M_n^{(k)}\le a_nx+b_n\big)\to G(x)\sum_{s=0}^{k-1}\frac{(-\log G(x))^{s}}{s!},
$$

and the vector $\big((M_n^{(j)}-b_n)/a_n\big)_{j\le k}$ converges in distribution to $\big(G^{\leftarrow}(e^{-\Gamma_j})\big)_{j\le k}$, where $\Gamma_1<\Gamma_2<\dots$ are the arrival times of a homogeneous Poisson process of rate $1$ on $(0,\infty)$ and $G^{\leftarrow}$ is the generalized inverse of $G$.

## Expansion

The key reduction is that $n(1-F(a_nx+b_n))\to-\log G(x)$, so the number of exceedances of $a_nx+b_n$ is binomial with parameters converging to a Poisson limit; this gives the one-dimensional statement. The joint statement follows from convergence of the exceedance point process $\sum_i\delta_{(X_i-b_n)/a_n}$ to a Poisson process with mean measure $-\log G$, which should be its own page, together with a continuous-mapping lemma for the $k$ largest points.

## Depends on

- [Maximum domain of attraction](../distribution-functions/extreme-value-distributions/maxima-attraction.md)
- [The exact law of a sample maximum](../distribution-functions/extreme-value-distributions/iid-maximum.md)

## Proof depends on

- [Maximum domain of attraction](../distribution-functions/extreme-value-distributions/maxima-attraction.md)
- [The exact law of a sample maximum](../distribution-functions/extreme-value-distributions/iid-maximum.md)
- [Poisson point process with σ-finite intensity](../../infinite-divisibility-regular-variation/poisson-point-process-with-sigma-finite-intensity.md)

## Sources

- M. R. Leadbetter, G. Lindgren and H. Rootzén, Extremes and Related Properties of Random Sequences and Processes, Springer Series in Statistics, Springer (1983), Chapter 2 (Exceedances of Levels and kth Largest Maxima), <https://doi.org/10.1007/978-1-4612-5449-2>
- S. I. Resnick, Extreme Values, Regular Variation, and Point Processes, Springer (1987), Chapter 4 (Point Processes), <https://doi.org/10.1007/978-0-387-75953-1>
