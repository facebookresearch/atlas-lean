# Edmonds–Johnson b-matching polytope theorem

The capacitated $b$-matching polytope of a finite graph is completely described by nonnegativity, edge capacities, vertex degree bounds, and the generalized blossom inequalities $x(E[U]) + x(F) \le \lfloor (b(U) + u(F)) / 2 \rfloor$ whenever $b(U) + u(F)$ is odd.

Let $G = (V, E)$ be a finite undirected simple graph, let $b : V \to \mathbb{Z}_{\ge 0}$, and let $u : E \to \mathbb{Z}_{\ge 0}$. For $U \subseteq V$ and $F \subseteq \delta(U)$, write $b(U) = \sum_{v \in U} b(v)$, $u(F) = \sum_{e \in F} u(e)$, $x(E[U]) = \sum_{e \subseteq U} x_e$, and $x(F) = \sum_{e \in F} x_e$.

1. (**Capacitated $b$-matching polytope**) The $u$-capacitated $b$-matching polytope $P_b^u(G)$ is the set of all $x \in \mathbb{R}^E$ satisfying

$$
0 \le x_e \le u(e) \; (e \in E), \qquad x(\delta(v)) \le b(v) \; (v \in V),
$$

together with the capacitated blossom inequalities

$$
x(E[U]) + x(F) \le \left\lfloor \frac{b(U) + u(F)}{2} \right\rfloor
$$

for all $U \subseteq V$ and $F \subseteq \delta(U)$ such that $b(U) + u(F)$ is odd.

2. (**Uncapacitated $b$-matching polytope**) Without edge capacities ($u \equiv \infty$), the $b$-matching polytope $P_b(G)$ is given by $x \ge 0$, $x(\delta(v)) \le b(v)$ for all $v \in V$, and $x(E[U]) \le \lfloor b(U) / 2 \rfloor$ for all $U \subseteq V$ with $b(U)$ odd.
3. (**Perfect case**) Replacing $x(\delta(v)) \le b(v)$ by $x(\delta(v)) = b(v)$ yields the perfect $u$-capacitated $b$-matching polytope, equivalently expressed via the odd-cut inequalities $x(\delta(U) \setminus F) + u(F) - x(F) \ge 1$ whenever $b(U) + u(F)$ is odd.

## Proof idea

Validity of each capacitated blossom inequality follows by summing $x(\delta(v)) \le b(v)$ over $v \in U$ and $x_e \le u(e)$ over $e \in F$, yielding $2 x(E[U]) + 2 x(F) \le b(U) + u(F)$, and dividing by $2$ and rounding down for integral $x$. For sufficiency, Tutte's reduction replaces each vertex $v$ by $b(v)$ copies and subdivides each edge $e$ into a 3-edge path with capacity-encoding copies, reducing $u$-capacitated $b$-matchings to ordinary $1$-matchings in an auxiliary graph; projecting Edmonds' matching polytope inequalities back onto $\mathbb{R}^E$ yields exactly the system above (with a direct polynomial-size proof via total dual integrality avoiding pseudo-polynomial expansion).

## Depends on

- [b-matchings and capacitated b-matchings](b-matching-and-capacitated-b-matching.md)
- [Edmonds' matching polytope theorem](../matching-polytope/matching-polytope-eq.md)

## Proof depends on

- [Edmonds' matching polytope theorem](../matching-polytope/matching-polytope-eq.md)
- [Cunningham–Marsh total dual integrality of the matching system](cunningham-marsh-tdi-matching-system.md)

## Sources

- J. Edmonds and E. L. Johnson, "Matching: a well-solved class of integer linear programs", in *Combinatorial Structures and Their Applications*, Gordon and Breach, 1970, 89–92.
- J. Edmonds and E. L. Johnson, "Matching, Euler tours and the Chinese postman", *Mathematical Programming* 5 (1973), 88–124, <https://doi.org/10.1007/BF01580113>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §31.2 Theorem 31.2 and §32.2 Theorem 32.2, <https://link.springer.com/book/9783540443896>
