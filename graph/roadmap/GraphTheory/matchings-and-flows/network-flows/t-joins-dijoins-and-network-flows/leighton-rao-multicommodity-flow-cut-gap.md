# Leighton–Rao multicommodity flow–cut gap theorem

For uniform-demand multicommodity flow on any $n$-vertex capacitated graph, the ratio between the sparsest cut and the maximum concurrent flow is $O(\log n)$, and for $k$-commodity general demands the flow–cut gap is $O(\log k)$, yielding polynomial-time logarithmic approximations for sparsest cut.

Let $G = (V, E)$ be a finite undirected graph on $n = |V| \ge 2$ vertices with nonnegative edge capacities $c : E \to \mathbb{R}_{\ge 0}$ and commodities $\{(s_i, t_i, d_i)\}_{i=1}^k$ ($k \ge 1$, $\sum_i d_i > 0$) with maximum concurrent flow $\lambda^* > 0$ and sparsest cut ratio $\phi^*$.

1. (**Leighton–Rao theorem, uniform demands**) When every unordered pair $\{u, v\}$ has unit demand $d_{uv} = 1$, there is an absolute constant $C > 0$ (independent of $n$ and $c$) such that

$$
\lambda^* \le \phi^* \le C \, (\log n) \, \lambda^*,
$$

and a cut achieving ratio at most $C (\log n) \lambda^*$ can be found in polynomial time. Moreover, constant-degree expander graphs show that this $\Theta(\log n)$ gap is tight up to constants.

2. (**Linial–London–Rabinovich / Aumann–Rabani general-demand bound**) For arbitrary nonnegative demands on $k \ge 2$ terminal pairs, there is an absolute constant $C' > 0$ such that

$$
\lambda^* \le \phi^* \le C' \, (\log k) \, \lambda^*.
$$

## Expansion

- Region growing and the sparse-cut or small-diameter alternative.
- Separation probabilities for random subsets at successive ball radii.
- Logarithmic distortion of finite $\ell_1$ embeddings for all vertex pairs and for the demand pairs alone.
- A decomposition into at most $mn$ cut semimetrics for $m$ coordinates on $n$ vertices.
- Polynomial-time threshold cut selection for uniform demands.
- The logarithmic lower bound on bounded-degree expanders.

## Depends on

- [Multicommodity flows and sparsest cuts](multicommodity-flow-and-sparsest-cut.md)
- [Metric duality for multicommodity flow feasibility](metric-duality-for-multicommodity-flow.md)

## Proof depends on

- [Metric duality for multicommodity flow feasibility](metric-duality-for-multicommodity-flow.md)
- [A minimizing semimetric exists even on a disconnected supply graph](../multicommodity-metric-duality/optimal-bounded-semimetric.md): the demand-normalized distance with minimum capacity cost.
- [Pair semimetrics and bundled pseudometrics](../multicommodity-metric-duality/is-semimetric-iff-pseudo-metric.md): the pseudometric on vertices used for the distance coordinates.
- [Distance to a nonempty set and intersection with an open ball](../../../../Topology/metric-spaces/hausdorff-distance-between-sets/distance-to-a-set-and-open-balls.md): for a nonempty sampled set $S$, the test for a coordinate $d(x,S)$ to be below a given radius.
- [The distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md): the upper bound on the change of a single coordinate, including the empty sample.
- [Distance in a finite $\ell_1$ product](../../../../Analysis/banach-spaces/sequence-spaces/geometry-of-finite-dimensional-p-spaces/distance-in-a-finite-l1-product.md): the distance between the vectors of subset distances, as a sum of absolute coordinate differences.
- [Cut-cone distances realized in finite-dimensional $\ell_1$](../multicommodity-metric-duality/cut-cone-iff-pi-lp-one.md): the cut representation of the finite $\ell_1$ distance.
- [Sparsest cut is the normalized cut-cone optimum](../multicommodity-metric-duality/cut-cone-minimum.md): the single-cut optimum among combinations with demand cost one.

## Sources

- T. Leighton and S. Rao, "Multicommodity max-flow min-cut theorems and their use in designing approximation algorithms", *Journal of the ACM* 46(6) (1999), 787–832, Theorems 1 and 2, <https://doi.org/10.1145/331524.331526>
- J. Bourgain, "On Lipschitz embedding of finite metric spaces in Hilbert space", *Israel Journal of Mathematics* 52 (1985), 46–52, <https://doi.org/10.1007/BF02776078>
- N. Linial, E. London, and Y. Rabinovich, "The geometry of graphs and some of its algorithmic applications", *Combinatorica* 15(2) (1995), 215–245, Theorem 4.1, <https://doi.org/10.1007/BF01200757>
- Y. Aumann and Y. Rabani, "An $O(\log k)$ approximate min-cut max-flow theorem and approximation algorithm", *SIAM Journal on Computing* 27(1) (1998), 291–301, <https://doi.org/10.1137/S0097539794285983>
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, §15.1 (Theorem 15.5 and Corollary 15.7), <https://doi.org/10.1017/CBO9780511921735>
