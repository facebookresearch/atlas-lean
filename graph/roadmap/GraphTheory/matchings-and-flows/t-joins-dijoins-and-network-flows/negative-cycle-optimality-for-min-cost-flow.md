# Negative-cycle optimality criterion for minimum-cost flows

A feasible network flow with prescribed vertex supplies and capacity bounds has minimum total cost if and only if its residual network contains no directed cycle of negative cost, equivalently if and only if there exist vertex potentials making every residual reduced cost nonnegative.

Let $D = (V, A)$ be a finite directed graph with real lower and upper arc capacities $l, u : A \to \mathbb{R}$, real arc costs $c : A \to \mathbb{R}$, and vertex supplies $b : V \to \mathbb{R}$. Let $f : A \to \mathbb{R}$ be a [feasible flow](../max-flow-min-cut-theorem/is-feasible-flow.md) ($l \le f \le u$ and $f(\delta^{\mathrm{out}}(v)) - f(\delta^{\mathrm{in}}(v)) = b(v)$ for all $v \in V$), and let $N_f$ be its residual network, whose [residual arcs](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/minimum-cost-flows-and-residual-potentials/residual-arc.md) are: a forward arc $a = (x, y)$ of cost $c(a)$ when $f(a) < u(a)$, and a reverse arc $a^{-1} = (y, x)$ of cost $-c(a)$ when $f(a) > l(a)$. Then the following three conditions are equivalent:

1. $f$ minimizes $\sum_{a \in A} c(a) g(a)$ over all feasible flows $g$ with supplies $b$ and bounds $l \le g \le u$.
2. $N_f$ contains no directed [elementary cycle](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/minimum-cost-flows-and-residual-potentials/is-elementary-cycle.md) of strictly negative total cost.
3. There exists a [residual potential](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/minimum-cost-flows-and-residual-potentials/is-residual-potential.md) $\pi : V \to \mathbb{R}$, that is, every arc $(x, y)$ of $N_f$ with residual cost $c_f(x, y)$ satisfies the reduced-cost condition

$$
c_f(x, y) + \pi(x) - \pi(y) \ge 0.
$$

## Related topics

- [Reduced-cost optimality certificate for minimum-cost flow](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/potential-certificate-for-minimum-cost-flow.md): the implications (2) $\Rightarrow$ (3) $\Rightarrow$ (1) with the least-walk-cost potential.

## Sources

- M. Klein, "A primal method for minimal cost flows with applications to the assignment and transportation problems", *Management Science* 14(3) (1967), 205–220, <https://doi.org/10.1287/mnsc.14.3.205>
- R. K. Ahuja, T. L. Magnanti, and J. B. Orlin, *Network Flows: Theory, Algorithms, and Applications*, Prentice Hall, 1993, §9.3, Theorems 9.1 and 9.3.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §12.2, Theorem 12.1, <https://link.springer.com/book/9783540443896>
- MIT 6.854, *Min Cost Flow*, lecture notes, "Deciding optimality" and "Prices and Reduced Costs", <https://courses.csail.mit.edu/6.854/21/Notes/n10-mincostflow.html>, stated there for circulations and flows of fixed value; the version above, with prescribed supplies and real lower and upper bounds, is derived here.
