# Uniform transport to an independent sample on a manifold

For the manifold and density of the sampled-manifold Dirichlet forms let $X_1,\ldots,X_n$ be independent with law $\mu$, $n\ge2$. For each $\beta>1$, with probability at least $1-Cn^{-\beta}$ there exists a measurable transport map $T:M\to\{X_1,\ldots,X_n\}$ with $T_\#\mu=\mu_n$ and

$$
\sup_{x\in M}d(x,T(x))\le B\,n^{-1/m}(\log n)^{q_m},\qquad
q_2=3/4,\quad q_m=1/m\quad(m\ge3).
$$

Here $C$ depends on $K,i_0,m,V(M)$ and $B$ may depend also on $a,\beta$.

## Depends on

- [Dirichlet forms for the unnormalized graph on a sampled manifold](dirichlet-forms-for-sampled-manifolds.md)
- [Monge's optimal transport problem and Kantorovich relaxation](../../../../../MeasureTheory/optimal-transport/geometric-and-dynamic-optimal-transport/monge-optimal-transport-problem.md)

## Proof depends on

- [Two-sided Hoeffding inequality for Bernoulli sums](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/hoeffding-bernoulli-sum-abs-tail.md)

## Expansion

Separate the bi-Lipschitz charts for the Voronoi cells, the transport cost of adjusting their masses and the Euclidean uniform transport bound inside each chart.

## Sources

- N. García Trillos, M. Gerlach, M. Hein and D. Slepčev, [*Error estimates for spectral convergence of the graph Laplacian on random geometric graphs toward the Laplace–Beltrami operator*](https://doi.org/10.1007/s10208-019-09436-w), Found. Comput. Math. 20 (2020), 827–887, [arXiv:1801.10108v1](https://arxiv.org/pdf/1801.10108v1#page=10), Theorem 2, (1.14), p. 10, with the density convention of (1.2), p. 5; §2.1, pp. 31–32, for the cell counts and local transports.
