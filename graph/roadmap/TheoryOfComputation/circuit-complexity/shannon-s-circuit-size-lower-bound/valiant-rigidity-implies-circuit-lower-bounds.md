# Valiant's rigidity theorem for linear circuits

Valiant introduced matrix rigidity and showed that sufficiently rigid matrices define linear maps that cannot be computed by linear circuits of linear size and logarithmic depth.

**Theorem (Valiant, 1977).** For a matrix $A \in F^{n \times n}$ over a field $F$ and $0 \le r \le n$, the rigidity $R_A(r)$ is the least number of entries of $A$ that must be changed to make its rank at most $r$. If for some constants $\varepsilon, \delta > 0$ a family $(A_n)$ satisfies $R_{A_n}(\varepsilon n) \ge n^{1 + \delta}$ for all large $n$, then no family of linear circuits over $F$ (gates computing $F$-linear combinations of two inputs) of size $O(n)$ and depth $O(\log n)$ computes the maps $x \mapsto A_n x$.

## Expansion

A linear circuit of size $O(n)$ and depth $O(\log n)$ is a directed acyclic graph; by Valiant's depth-reduction lemma on graphs, deleting $O(n/\log\log n)$ edges leaves a graph in which every path has length at most $\varepsilon' \log n$. Each output then depends on at most $n^{\varepsilon'}$ inputs through the remaining graph, while the removed edges contribute a matrix of rank at most $\varepsilon n$. Thus $A_n$ is a low-rank matrix plus a matrix with $n^{1 + \varepsilon'}$ nonzeros, contradicting rigidity.

Key unstated prerequisites needed before this node is ready for formalization:

- Linear circuits over a field and the matrix they compute.
- Valiant's graph lemma: removing few edges shortens all paths in a bounded-indegree DAG.

## Depends on

None.

## Proof depends on

- [Arithmetic circuit](../../algebraic-complexity/arithmetic-circuits/arithmetic-circuit.md)

## Sources

- L. G. Valiant, "Graph-theoretic arguments in low-level complexity", Mathematical Foundations of Computer Science 1977, Lecture Notes in Computer Science 53, Springer (1977), 162–176, [doi:10.1007/3-540-08353-7_135](https://doi.org/10.1007/3-540-08353-7_135) (main theorem, stated in the abstract and Section 1).
