# Pătrașcu–Williams: k-dominating set is SETH-hard

Pătrașcu and Williams showed that improving the trivial n^k algorithm for k-dominating set by a polynomial factor would refute the Strong Exponential Time Hypothesis.

**Theorem (Pătrașcu–Williams, 2010).** For every integer $k \ge 3$ and every $\varepsilon > 0$: if there is an algorithm deciding whether an $n$-vertex graph has a dominating set of size $k$ in time $O(n^{k - \varepsilon})$, then there is $\delta > 0$ such that CNF-SAT on $n$ variables and $m$ clauses is solvable in time $O(2^{(1 - \delta) n} \mathrm{poly}(m))$, contradicting the Strong Exponential Time Hypothesis.

## Expansion

Split the $n$ variables of a CNF with $m$ clauses into $k$ groups of $n/k$ variables and create a vertex for each of the $2^{n/k}$ assignments of each group, forming a clique on each group's vertices, together with $m$ clause vertices. Connect an assignment vertex to the clauses it satisfies and add a gadget forcing one assignment vertex per group in any dominating set of size $k$. A $k$-dominating set then exists exactly when the formula is satisfiable, and the graph has $N = k 2^{n/k} + m$ vertices, so an $N^{k - \varepsilon}$ algorithm solves CNF-SAT in time $2^{(1 - \varepsilon/k) n} \mathrm{poly}(m)$. The graph has $k \cdot 2^{n/k}$ assignment vertices, $m$ clause vertices and $O(k)$ gadget vertices, so $N = O(k 2^{n/k} + m)$ vertices, and it is constructed in time $O(N^2)$; an $O(N^{k - \varepsilon})$-time algorithm therefore decides satisfiability in time $O(2^{(1 - \varepsilon/k) n}\mathrm{poly}(m))$.

Key unstated prerequisites needed before this node is ready for formalization:

- The Strong Exponential Time Hypothesis for CNF-SAT with $m = \mathrm{poly}(n)$ clauses.
- Split-and-list reductions from CNF-SAT to graph problems with $2^{n/k}$ vertices per part.

## Depends on

- [SETH implies the Orthogonal Vectors hypothesis](../fine-grained-hypotheses/seth-implies-the-orthogonal-vectors-hypothesis.md)

## Proof depends on

- [SETH implies the Orthogonal Vectors hypothesis](../fine-grained-hypotheses/seth-implies-the-orthogonal-vectors-hypothesis.md)

## Sources

- M. Pătrașcu and R. Williams, "On the possibility of faster SAT algorithms", Proceedings of the 21st Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2010), 1065–1075, [doi:10.1137/1.9781611973075.86](https://doi.org/10.1137/1.9781611973075.86) (main theorem, stated in the abstract and Section 1).
