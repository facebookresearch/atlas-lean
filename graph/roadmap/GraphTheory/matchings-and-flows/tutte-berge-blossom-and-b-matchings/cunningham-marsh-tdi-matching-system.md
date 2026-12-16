# Cunningham–Marsh total dual integrality of the matching system

Edmonds' inequality system for the matching polytope of any finite simple graph is totally dual integral: for every integral edge-weight vector, the dual linear program has an integral optimal solution supported on a laminar family of odd vertex subsets.

Let $G = (V, E)$ be a finite simple undirected graph, and let $\mathcal{O}(V)$ be the family of odd subsets $U \subseteq V$ with $|U| \ge 3$. Consider Edmonds' matching polytope inequality system:

$$
x_e \ge 0 \; (e \in E), \qquad \sum_{e \in \delta(v)} x_e \le 1 \; (v \in V), \qquad \sum_{e \in E[U]} x_e \le \left\lfloor \frac{|U|}{2} \right\rfloor \; (U \in \mathcal{O}(V)).
$$

1. (**Total dual integrality**) This system is totally dual integral: for every integral weight vector $w \in \mathbb{Z}^E$, there exist nonnegative integers $y_v \in \mathbb{Z}_{\ge 0}$ ($v \in V$) and $z_U \in \mathbb{Z}_{\ge 0}$ ($U \in \mathcal{O}(V)$) satisfying

$$
y_u + y_v + \sum_{U \in \mathcal{O}(V),\; e \subseteq U} z_U \ge w_e \qquad \text{for all } e = \{u, v\} \in E,
$$

such that the maximum weight of a matching $M$ equals $\sum_v y_v + \sum_U \lfloor |U|/2 \rfloor z_U$.

2. (**Laminar support and algorithmic computation**) Moreover, the integral dual optimum $(y, z)$ can be chosen so that $\{ U \in \mathcal{O}(V) : z_U > 0 \}$ is a laminar family of odd subsets of $V$, and the Cunningham–Marsh primal algorithm computes both an optimal matching $M$ and such an integral dual certificate in polynomial time.

For the perfect matching polytope with $x(\delta(v)) = 1$, the odd-set system $x(E[U]) \le \lfloor |U|/2 \rfloor$ remains totally dual integral (with $y_v \in \mathbb{Z}$ unrestricted in sign), whereas the equivalent odd-cut form $x(\delta(U)) \ge 1$ is in general only totally dual half-integral (yielding an integral dual whenever all edge weights are even).

## Proof idea

First observe that for any optimal dual solution $(y^*, z^*) \ge 0$ of Edmonds' matching polytope LP on $(G, w)$ ($w \in \mathbb{Z}^E$), whenever some $y^*_v \ge 1$ (respectively $z^*_U \ge 1$), subtracting $1$ from that dual variable and lowering $w$ by $1$ on $\delta(v)$ (respectively on $E[U]$) leaves a feasible dual solution for the reduced weights with objective lowered by $1$ (respectively $\lfloor |U|/2 \rfloor$), so weak LP duality guarantees that the maximum matching weight drops by that exact amount. To establish integral dual optimality for all $w \in \mathbb{Z}^E$ without fractional remainders, Cunningham and Marsh's primal algorithm (and Schrijver's inductive proof via Edmonds' matching polytope and laminar odd-set uncrossing) maintains a matching $M$ together with an integral laminar dual $(y, z) \in \mathbb{Z}_{\ge 0}$ on blossoms, updating both integrally via augmenting paths and dual shifts until complementary slackness holds, certifying $\max_M w(M) = \sum_v y_v + \sum_U \lfloor |U|/2 \rfloor z_U$.

## Depends on

- [Edmonds' matching polytope theorem](../matching-polytope/matching-polytope-eq.md)
- [Totally dual integral system](../../../Geometry/convex-geometry/linear-and-integer-optimization/total-dual-integrality/is-tdi.md)

## Proof depends on

- [Edmonds' matching polytope theorem](../matching-polytope/matching-polytope-eq.md)
- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Sources

- W. H. Cunningham and A. B. Marsh III, "A primal algorithm for optimum matching", *Mathematical Programming Study* 8 (1978), 50–72, <https://doi.org/10.1007/BFb0121194>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, Ch. 25 (§25.2), <https://link.springer.com/book/9783540443896>
