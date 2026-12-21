# Lucchesi–Younger theorem

In every finite directed graph, the minimum cardinality of a dijoin equals the maximum number of pairwise arc-disjoint directed cuts, and the directed-cut covering linear system is totally dual integral.

Let $D = (V, A)$ be a finite directed graph, and let $\mathcal{C}(D)$ denote the family of all directed cuts $\delta^{\mathrm{in}}(U)$ of $D$ (where $\emptyset \ne U \subsetneq V$, $\delta^{\mathrm{out}}(U) = \emptyset$, and $\delta^{\mathrm{in}}(U) \ne \emptyset$).

1. (**Unweighted min-max**) The minimum size of a dijoin equals the maximum number of pairwise arc-disjoint directed cuts:

$$
\min \{ |J| : J \subseteq A \text{ is a dijoin} \} = \max \{ k : \exists C_1, \dots, C_k \in \mathcal{C}(D) \text{ pairwise disjoint} \}.
$$

2. (**Weighted TDI form**) The linear system $x \ge 0$, $x(C) \ge 1$ for all $C \in \mathcal{C}(D)$ is totally dual integral: for every $w : A \to \mathbb{Z}_{\ge 0}$, the minimum weight of a dijoin equals the maximum total multiplicity $\sum_{C \in \mathcal{C}(D)} y_C$ over $y : \mathcal{C}(D) \to \mathbb{Z}_{\ge 0}$ satisfying $\sum_{C \ni a} y_C \le w(a)$ for all $a \in A$. Moreover, an optimal packing $y$ can be chosen whose shores form a cross-free family (for any two shores $U, W$: $U \subseteq W$, $W \subseteq U$, $U \cap W = \emptyset$ or $U \cup W = V$).

## Proof idea

The family $\mathcal{U}$ of sink shores $\emptyset \ne U \subsetneq V$ with $\delta^{\mathrm{out}}(U) = \emptyset$ is a crossing family (whenever $U, W \in \mathcal{U}$ satisfy $U \cap W \ne \emptyset$ and $U \cup W \ne V$, both $U \cup W$ and $U \cap W$ lie in $\mathcal{U}$), and for every crossing pair $U, W \in \mathcal{U}$

$$
\chi^{\delta^{\mathrm{in}}(U)} + \chi^{\delta^{\mathrm{in}}(W)} = \chi^{\delta^{\mathrm{in}}(U \cup W)} + \chi^{\delta^{\mathrm{in}}(U \cap W)}.
$$

By uncrossing (Lovász's 1976 proof and Frank's submodular-flow specialization), an optimal dual solution $y$ minimizing $\sum_U y_U |U|(|V| - |U|)$ has cross-free support; the incidence matrix of a cross-free family of directed cuts is totally unimodular (it is the transpose of a network matrix), yielding an integral primal–dual optimum and total dual integrality.

## Depends on

- [Directed cuts and dijoins](directed-cut-and-dijoin.md)
- [Totally dual integral system](../../../../Geometry/convex-geometry/linear-and-integer-optimization/total-dual-integrality/is-tdi.md)

## Proof depends on

- [Directed cuts and dijoins](directed-cut-and-dijoin.md)
- [Strong linear programming duality](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)
- [Edmonds–Giles theorem](../../../../Geometry/convex-geometry/linear-and-integer-optimization/total-dual-integrality/extreme-points-integral-of-is-tdi.md)

## Sources

- C. L. Lucchesi and D. H. Younger, "A minimax theorem for directed graphs", *Journal of the London Mathematical Society* (2) 17(3) (1978), 369–374, Theorem, <https://doi.org/10.1112/jlms/s2-17.3.369>
- L. Lovász, "On two minimax theorems in graph", *Journal of Combinatorial Theory, Series B* 21(2) (1976), 96–103, <https://doi.org/10.1016/0095-8956(76)90049-6>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, §55.1, Theorem 55.1, <https://link.springer.com/book/9783540443896>
