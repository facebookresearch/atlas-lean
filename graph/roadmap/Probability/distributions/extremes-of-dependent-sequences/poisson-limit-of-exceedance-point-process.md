# Poisson limit of the point process of exceedances

When the expected number of exceedances of a level among n observations tends to tau, the times of exceedance, rescaled to (0,1], converge to a homogeneous Poisson process of intensity tau.

**Theorem.** Let $(\xi_i)_{i\ge1}$ be either independent with common distribution function $F$, or strictly stationary with marginal $F$ and satisfying Leadbetter's conditions $D(u_n)$ and $D'(u_n)$. Let $u_n$ be levels with $n(1-F(u_n))\to\tau\in(0,\infty)$ and define the point processes on $(0,1]$

$$
N_n=\sum_{i=1}^{n}\delta_{i/n}\,\mathbf 1\{\xi_i>u_n\}.
$$

Then $N_n$ converges in distribution, as random point measures on $(0,1]$ with the vague topology, to a homogeneous Poisson process of intensity $\tau$. In particular, for disjoint intervals $I_1,\dots,I_m\subset(0,1]$, the counts $N_n(I_1),\dots,N_n(I_m)$ converge jointly to independent Poisson variables with means $\tau|I_1|,\dots,\tau|I_m|$.

## Expansion

By Kallenberg's criterion it suffices to show $EN_n(I)\to\tau|I|$ for intervals and $P(N_n(B)=0)\to e^{-\tau|B|}$ for finite unions $B$ of intervals. The first is immediate from stationarity; in the independent case the second is the binomial-to-Poisson limit, and in the dependent case it follows from the block approximation under $D(u_n)$ and the anti-clustering condition $D'(u_n)$ applied interval by interval. Pages needed: Kallenberg's criterion for simple point processes and the block lemma.

## Depends on

- [A moving cutoff for an IID maximum](../distribution-functions/extreme-value-distributions/maxima-tail-criterion.md)
- [Poisson point process with σ-finite intensity](../../infinite-divisibility-regular-variation/poisson-point-process-with-sigma-finite-intensity.md)

## Proof depends on

- [A moving cutoff for an IID maximum](../distribution-functions/extreme-value-distributions/maxima-tail-criterion.md)
- [Poisson point process with σ-finite intensity](../../infinite-divisibility-regular-variation/poisson-point-process-with-sigma-finite-intensity.md)
- [Extremal types theorem for stationary sequences](extremal-types-theorem-for-stationary-sequences.md)

## Sources

- M. R. Leadbetter, G. Lindgren and H. Rootzén, Extremes and Related Properties of Random Sequences and Processes, Springer Series in Statistics, Springer (1983), Chapter 5 (Convergence of the Point Process of Exceedances, and the Distribution of kth Largest Maxima), <https://doi.org/10.1007/978-1-4612-5449-2>
- S. I. Resnick, Extreme Values, Regular Variation, and Point Processes, Springer (1987), Chapter 4 (Point Processes), <https://doi.org/10.1007/978-0-387-75953-1>
