# Metric duality for multicommodity flow feasibility

By linear programming duality, a fractional multicommodity flow satisfies all demands within shared capacities if and only if for every nonnegative edge-length metric, the capacity-weighted sum of edge lengths is at least the demand-weighted sum of terminal distances.

Let $G = (V, E)$ be a finite undirected graph with nonnegative capacities $c : E \to \mathbb{R}_{\ge 0}$ and commodities $\{(s_i, t_i, d_i)\}_{i=1}^k$ with $d_i \ge 0$ and $\sum_{i=1}^k d_i > 0$.

1. (**Japanese theorem / Onaga–Kakusho–Iri**) A multicommodity flow of throughput $\lambda = 1$ exists if and only if for every nonnegative length function $\ell : E \to \mathbb{R}_{\ge 0}$,

$$
\sum_{e \in E} c(e)\, \ell(e) \ge \sum_{i=1}^k d_i\, \operatorname{dist}_\ell(s_i, t_i),
$$

where $\operatorname{dist}_\ell(s_i, t_i)$ is the shortest-path distance between $s_i$ and $t_i$ under edge lengths $\ell$.

2. (**Semimetric dual of maximum concurrent flow**) The maximum concurrent flow value $\lambda^*$ equals the optimal value of the semimetric linear program

$$
\lambda^* = \inf \left\{ \sum_{e \in E} c(e)\, d(e) : d \text{ a semimetric on } V,\; \sum_{i=1}^k d_i\, d(s_i, t_i) = 1 \right\}.
$$

3. (**Cut cone and strict flow–cut gap**) Restricting the infimum in (2) to cut semimetrics ($\ell_1$-embeddable semimetrics, i.e., nonnegative combinations of cut metrics $\delta_S$) yields exactly the sparsest cut value $\phi^*$. For $k \ge 3$ commodities (and already on the $K_{2,3}$ graph with $k = 4$ unit-demand pairs), $\lambda^*$ can be strictly smaller than $\phi^*$.

## Proof idea

Write the maximum concurrent flow problem as an LP in path-flow variables $f_i(P) \ge 0$ and $\lambda \ge 0$. The dual LP assigns nonnegative edge lengths $\ell(e) \ge 0$ to capacity constraints and scalars $z_i \ge 0$ to demand constraints, subject to $z_i \le \sum_{e \in P} \ell(e)$ for every $P \in \mathcal{P}_i$ (maximally $z_i = \operatorname{dist}_\ell(s_i, t_i)$) and $\sum_i d_i z_i \ge 1$, minimizing $\sum_e c(e) \ell(e)$. Strong LP duality equates $\lambda^*$ to the minimum over shortest-path semimetrics $d(u, v) = \operatorname{dist}_\ell(u, v)$, giving (1) and (2). Since every $\ell_1$-embeddable semimetric is a conic combination of cut metrics $\sum_S \alpha_S \mathbf{1}_{\delta(S)}$, the ratio $\sum_e c(e) d(e) / \sum_i d_i d(s_i, t_i)$ over cut-cone metrics attains its minimum at a single cut $\delta(S)$, giving $\phi^*$.

## Depends on

- [Multicommodity flows and sparsest cuts](multicommodity-flow-and-sparsest-cut.md)

## Proof depends on

- [Multicommodity flows and sparsest cuts](multicommodity-flow-and-sparsest-cut.md)
- [Strong linear programming duality](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Sources

- K. Onaga and O. Kakusho, "On feasibility conditions of multicommodity flows in networks", *IEEE Transactions on Circuit Theory* 18(4) (1971), 425–429, <https://doi.org/10.1109/TCT.1971.1083312>
- M. Iri, "On an extension of the maximum-flow minimum-cut theorem to multicommodity flows", *Journal of the Operations Research Society of Japan* 13(3) (1971), 129–135
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. C, Algorithms and Combinatorics 24, Springer, 2003, Ch. 70 (§70.10–70.11), <https://link.springer.com/book/9783540443896>
