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

- [Two-sided Hoeffding inequality for Bernoulli sums](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/hoeffding-bernoulli-sum-abs-tail.md), for the numbers of sample points in the cells
- [Covering a closed manifold by normal cubes](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/covering-a-closed-manifold-by-normal-cubes.md)
- [Uniform transport between nearby densities on a closed manifold](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/uniform-transport-between-nearby-densities-on-a-manifold.md), for the adjustment of the masses
- [Uniform transport to an independent sample in a cube](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/uniform-transport-to-an-independent-sample-in-a-cube.md), for the transport inside each cell
- [Sierpiński's theorem on atomless measures](../../../../../MeasureTheory/measures/atomless-measures/is-atomless-exists-subset-measure-eq.md), for a transport map in place of a coupling
- [Gluing lemma](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/exists-gluing.md), to compose couplings
- [Prokhorov's theorem](../../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md), [Portmanteau: upper bound on closed sets](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/portmanteau-upper-bound-on-closed-sets.md) and [Probability measures on a separable space form a metrizable space](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-separable-space-are-metrizable.md), for the measurability of the event that a transport map exists

## Expansion

The steps of a proof have pages, listed above: charts with controlled constants, the transport cost of adjusting the masses, and the Euclidean transport bound inside each chart. The proof uses overlapping normal cubes, to which the sample points are assigned at random, in place of the Voronoi cells of the source. It remains to settle the Euclidean bound and to compare the proof with §2.1 of the article cited below.

## Sources

- N. García Trillos, M. Gerlach, M. Hein and D. Slepčev, [*Error estimates for spectral convergence of the graph Laplacian on random geometric graphs toward the Laplace–Beltrami operator*](https://doi.org/10.1007/s10208-019-09436-w), Found. Comput. Math. 20 (2020), 827–887, [arXiv:1801.10108v1](https://arxiv.org/pdf/1801.10108v1#page=10), Theorem 2, (1.14), p. 10, with the density convention of (1.2), p. 5; §2.1, pp. 31–32, for the cell counts and local transports.
