# Pitman-Yor process: two-parameter stick-breaking representation

Stick-breaking with independent Beta(1 - sigma, theta + k sigma) breaks produces the two-parameter GEM weights, the size-biased Poisson-Dirichlet frequencies, and, with independent draws from a diffuse base measure, a random measure whose ties follow the two-parameter Chinese restaurant process.

**Theorem (Pitman–Yor).** Let $0\le\sigma<1$ and $\theta>-\sigma$. Let $V_1,V_2,\dots$ be independent with $V_k\sim\mathrm{Beta}(1-\sigma,\theta+k\sigma)$, and set $W_1=V_1$ and $W_k=V_k\prod_{j<k}(1-V_j)$. Then:

1. $\sum_kW_k=1$ almost surely, and $(W_k)$ has the $\mathrm{GEM}(\sigma,\theta)$ law; its decreasing rearrangement has the two-parameter Poisson–Dirichlet law $\mathrm{PD}(\sigma,\theta)$, and $(W_k)$ is a size-biased permutation of it.
2. If $Z_1,Z_2,\dots$ are i.i.d. from a diffuse probability measure $G_0$ on a Polish space, independent of $(V_k)$, the random measure $P=\sum_kW_k\delta_{Z_k}$ is the Pitman–Yor process $\mathrm{PY}(\sigma,\theta,G_0)$. If $X_1,\dots,X_n$ are i.i.d. from $P$ given $P$, the partition of $\{1,\dots,n\}$ induced by ties has the exchangeable partition probability function

$$
p(n_1,\dots,n_k)=\frac{\prod_{i=1}^{k-1}(\theta+i\sigma)}{(\theta+1)_{n-1}}\prod_{j=1}^{k}(1-\sigma)_{n_j-1},
$$

where $(x)_m=x(x+1)\cdots(x+m-1)$ and $(x)_0=1$.

For $\sigma=0$ this is Sethuraman's representation of the Dirichlet process with total mass $\theta$, and the formula reduces to the Ewens sampling formula.

## Expansion

Define the two-parameter GEM and Poisson–Dirichlet laws, size-biased permutation, and exchangeable partition probability functions. Prove $\sum_kW_k=1$ from $E\prod_{j\le k}(1-V_j)\to0$. Identify the law of the ranked weights through the stable-subordinator construction or through the residual allocation characterization of Pitman. Derive the partition formula by computing the predictive (two-parameter Chinese restaurant) rule: a new table with probability $(\theta+k\sigma)/(\theta+n)$ and table $j$ with probability $(n_j-\sigma)/(\theta+n)$.

## Depends on

- [The GEM law](../the-gem-and-poisson-dirichlet-laws-on-sequences/gem-measure.md)
- [Stick-breaking process](../dirichlet-process/stick-breaking-process.md)

## Proof depends on

- [The GEM law](../the-gem-and-poisson-dirichlet-laws-on-sequences/gem-measure.md)
- [Stick-breaking process](../dirichlet-process/stick-breaking-process.md)
- [Chinese restaurant process](../blackwell-macqueen-urn/crp.md)

## Sources

- J. Pitman and M. Yor, *The two-parameter Poisson–Dirichlet distribution derived from a stable subordinator*, Annals of Probability 25(2) (1997), 855–900, Section 1, <https://doi.org/10.1214/aop/1024404422>.
- J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer (2006), Chapter 3, <https://doi.org/10.1007/b11601500>.
