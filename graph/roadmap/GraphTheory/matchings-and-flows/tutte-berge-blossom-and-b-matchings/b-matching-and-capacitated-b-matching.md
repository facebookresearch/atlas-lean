# b-matchings and capacitated b-matchings

A $b$-matching generalizes a graph matching by allowing each vertex $v$ to have degree at most a prescribed nonnegative integer $b(v)$ and allowing edges to be taken with nonnegative integer multiplicities, optionally bounded above by edge capacities $u(e)$.

Let $G = (V, E)$ be a finite undirected graph (allowing parallel edges; loops, if present, contribute $2$ to the degree of their endpoint), let $b : V \to \mathbb{Z}_{\ge 0}$ be vertex degree bounds, and let $u : E \to \mathbb{Z}_{\ge 0} \cup \{\infty\}$ be edge capacities.

1. A **$b$-matching** is an integral vector $x \in \mathbb{Z}_{\ge 0}^E$ such that

$$
x(\delta(v)) := \sum_{e \in \delta(v)} x_e \le b(v) \qquad \text{for every } v \in V
$$

(where a loop $e$ at $v$ is counted with coefficient $2$).

2. A **$u$-capacitated $b$-matching** is a $b$-matching additionally satisfying $x_e \le u(e)$ for every $e \in E$. When $u \equiv 1$ and $G$ is simple, $u$-capacitated $b$-matchings are called **simple $b$-matchings**; when $b \equiv 1$ and $u \equiv 1$, they coincide with ordinary matchings.
3. A $b$-matching is **perfect** if $x(\delta(v)) = b(v)$ for every $v \in V$.
4. The **$u$-capacitated $b$-matching polytope** $P_b^u(G) \subseteq \mathbb{R}^E$ is the convex hull of all $u$-capacitated $b$-matchings of $G$.

## Depends on

- [Incidence vector of a subgraph's edges](../matching-polytope/edge-incidence.md)

## Proof depends on

None.

## Sources

- J. Edmonds and E. L. Johnson, "Matching: a well-solved class of integer linear programs", in *Combinatorial Structures and Their Applications*, Gordon and Breach, 1970, 89–92.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §31.1 and §32.1, <https://link.springer.com/book/9783540443896>
