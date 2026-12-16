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

A complete expansion breaks this frontier theorem into modular sub-results:

- **Region growing in a dual metric** (Leighton–Rao 1999, §3): given an optimal dual semimetric $d$ of volume $V_0 = \sum_e c(e) d(e)$, growing metric balls around vertices stops at a radius with boundary-to-volume ratio $O(\log n)$, either extracting a sparse cut or bounding the diameter of a high-volume core.
- **Bourgain's $\ell_1$-embedding theorem** (Bourgain 1985; Linial–London–Rabinovich 1995): every $n$-point finite metric space embeds into $(\mathbb{R}^m, \|\cdot\|_1)$ with multiplicative distortion $O(\log n)$ via randomized subset-distance coordinates (and into $\ell_1$ with distortion $O(\log k)$ with respect to $k$ terminal pairs).
- **Cut-cone decomposition of $\ell_1$ metrics**: expressing any finite $\ell_1$ semimetric explicitly as a nonnegative combination of at most $m n$ cut semimetrics, and extracting the best threshold cut attaining $\phi(S) \le \text{distortion} \cdot \lambda^*$.
- **Tight $\Omega(\log n)$ lower bound on bounded-degree expanders**: proving that on a $3$-regular expander graph, $\phi^* = \Omega(1/n)$ while $\lambda^* = O(1 / (n \log n))$ because the average pairwise graph distance is $\Omega(\log n)$.

## Depends on

- [Multicommodity flows and sparsest cuts](multicommodity-flow-and-sparsest-cut.md)
- [Metric duality for multicommodity flow feasibility](metric-duality-for-multicommodity-flow.md)

## Proof depends on

- [Metric duality for multicommodity flow feasibility](metric-duality-for-multicommodity-flow.md)

## Sources

- T. Leighton and S. Rao, "Multicommodity max-flow min-cut theorems and their use in designing approximation algorithms", *Journal of the ACM* 46(6) (1999), 787–832, Theorems 1 and 2, <https://doi.org/10.1145/331524.331526>
- J. Bourgain, "On Lipschitz embedding of finite metric spaces in Hilbert space", *Israel Journal of Mathematics* 52 (1985), 46–52, <https://doi.org/10.1007/BF02776078>
- N. Linial, E. London, and Y. Rabinovich, "The geometry of graphs and some of its algorithmic applications", *Combinatorica* 15(2) (1995), 215–245, Theorem 4.1, <https://doi.org/10.1007/BF01200757>
- Y. Aumann and Y. Rabani, "An $O(\log k)$ approximate min-cut max-flow theorem and approximation algorithm", *SIAM Journal on Computing* 27(1) (1998), 291–301, <https://doi.org/10.1137/S0097539794285983>
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, §15.1 (Theorem 15.5 and Corollary 15.7), <https://doi.org/10.1017/CBO9780511921735>
