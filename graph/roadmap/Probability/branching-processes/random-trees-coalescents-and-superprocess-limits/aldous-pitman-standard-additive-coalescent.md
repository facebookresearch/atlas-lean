# Aldous-Pitman standard additive coalescent

Cutting the Brownian continuum random tree at Poisson points along its skeleton and reversing time produces the standard additive coalescent, whose marginals are conditioned jump sizes of a stable subordinator of index one half.

**Theorem (Aldous–Pitman).** Let $\mathcal S=\{x_1\ge x_2\ge\cdots\ge0:\sum_ix_i=1\}$ with the $\ell^1$ metric, and consider the additive coalescent on $\mathcal S$, in which each pair of clusters of masses $x_i,x_j$ merges at rate $x_i+x_j$. Let $\mathcal T$ be the Brownian continuum random tree coded by $2\mathbf e$, so that uniform random labelled trees on $n$ vertices with graph distances multiplied by $n^{-1/2}$ converge to $\mathcal T$; let $\ell$ be its length measure on the skeleton and its mass measure have total mass $1$. Let $\Pi$ be a Poisson point process on $\operatorname{skel}(\mathcal T)\times[0,\infty)$ with intensity $\ell\otimes d\lambda$, and for $\lambda\ge0$ let $Y(\lambda)\in\mathcal S$ be the decreasing sequence of masses of the connected components of $\mathcal T$ after removing the points $\{v:(v,s)\in\Pi,\ s\le\lambda\}$. Then:

1. the process $X(t)=Y(e^{-t})$, $t\in\mathbb R$, has the finite-dimensional distributions of the standard additive coalescent, the limit as $n\to\infty$ of the additive coalescent started at time $-\tfrac12\log n$ from $n$ clusters of mass $1/n$; its version obtained by taking right limits is càdlàg;
2. for each $t$, with $s=e^{-t}$, let $(S_u)$ be the stable subordinator with $\mathbb Ee^{-qS_u}=e^{-u\sqrt{2q}}$, jump intensity measure $\nu_s(dx)=s(2\pi)^{-1/2}x^{-3/2}dx$ on $(0,\infty)$ for its jumps during the time interval $[0,s]$, and density $f_s(r)=s(2\pi r^3)^{-1/2}e^{-s^2/(2r)}$ of $S_s$. Then $X(t)$ has the law of the decreasing rearrangement of a sequence $(V_k)_{k\ge1}$ with $\sum_kV_k=1$ defined by size-biased sampling: given $V_1,\dots,V_k$ with $R_k=1-\sum_{i\le k}V_i>0$ ($R_0=1$), $V_{k+1}$ has density $x\,\nu_s(x)\,f_s(R_k-x)/(R_k f_s(R_k))$ on $(0,R_k)$. This is the canonical version, continuous in the total, of the conditional law of the ranked jumps of $S$ on $[0,s]$ given $S_s=1$.

## Expansion

Realize finite additive coalescents by removing edges from uniform random labelled trees in uniform random order, which reverses the additive coalescent started from equal masses. Pass to the limit using convergence of uniform random trees, rescaled by n^{-1/2}, to the Brownian continuum random tree, with Poisson logging on skeleton times cut-time as the limit of uniform edge removals, and identify the entrance time -1/2 log n. Compute the marginal law of the logged masses from the self-similar fragmentation structure, identifying it with conditioned jumps of the stable subordinator with exponent sqrt(2q).

## Depends on

- [Aldous: critical Galton-Watson trees converge to the Brownian continuum random tree](aldous-brownian-continuum-random-tree.md)
- [Subordinators and the Lévy–Khintchine Laplace exponent](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/subordinators-and-laplace-exponent.md)

## Proof depends on

- [Aldous: critical Galton-Watson trees converge to the Brownian continuum random tree](aldous-brownian-continuum-random-tree.md)
- [Subordinators and the Lévy–Khintchine Laplace exponent](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/subordinators-and-laplace-exponent.md)
- [Poisson random measure with σ-finite intensity](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)

## Sources

- D. Aldous and J. Pitman, The standard additive coalescent, Annals of Probability 26 (1998), 1703-1726, Proposition 2, Theorems 3-4 and Corollary 5, <https://doi.org/10.1214/aop/1022855879>.
