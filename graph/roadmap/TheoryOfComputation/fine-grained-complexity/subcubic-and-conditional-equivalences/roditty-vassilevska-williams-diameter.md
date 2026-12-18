# Roditty–Vassilevska Williams: SETH-hardness of approximating the diameter

Roditty and Vassilevska Williams showed that, under SETH, distinguishing diameter two from three in sparse graphs needs essentially quadratic time, while a 3/2-approximation runs in subquadratic time.

**Theorem (Roditty–Vassilevska Williams, 2013).** Assume the Strong Exponential Time Hypothesis. Then for every $\delta > 0$ there is no algorithm that, given a connected undirected unweighted graph with $n$ vertices and $m \ge n - 1$ edges, decides whether its diameter is $2$ or $3$ in time $O(m^{2 - \delta})$; consequently, for every $\varepsilon > 0$, no $O(m^{2 - \delta})$-time algorithm outputs on every such graph a number $D'$ with $(2/3 + \varepsilon)D \le D' \le D$, where $D$ is the diameter. On the other hand, there is a randomized algorithm running in time $\tilde{O}(m \sqrt{n})$ that, on every connected undirected unweighted graph, outputs with probability at least $1 - 1/n$ an integer $D'$ with $\lfloor 2D/3 \rfloor \le D' \le D$.

## Expansion

The lower bound reduces Orthogonal Vectors with $N$ vectors of dimension $d = O(\log N)$ to diameter: build a graph with a vertex per vector on each side, a vertex per coordinate, and two extra hubs, with edges encoding membership of coordinates; two vectors are orthogonal exactly when their distance is $3$, otherwise all distances are at most $2$. The algorithm samples a set of $\tilde{O}(\sqrt{n})$ vertices, runs BFS from them and from the vertex farthest from the sample, and argues by case analysis on the radius of the sample's neighbourhoods.

Key unstated prerequisites needed before this node is ready for formalization:

- The Orthogonal Vectors problem and its SETH hardness.
- Breadth-first search distance estimates from random samples.

## Depends on

- [SETH implies the Orthogonal Vectors hypothesis](../fine-grained-hypotheses/seth-implies-the-orthogonal-vectors-hypothesis.md)

## Proof depends on

- [SETH implies the Orthogonal Vectors hypothesis](../fine-grained-hypotheses/seth-implies-the-orthogonal-vectors-hypothesis.md)

## Sources

- L. Roditty and V. Vassilevska Williams, "Fast approximation algorithms for the diameter and radius of sparse graphs", Proceedings of the 45th Annual ACM Symposium on Theory of Computing (STOC 2013), 515–524, [doi:10.1145/2488608.2488673](https://doi.org/10.1145/2488608.2488673) (main theorem, stated in the abstract and Section 1).
