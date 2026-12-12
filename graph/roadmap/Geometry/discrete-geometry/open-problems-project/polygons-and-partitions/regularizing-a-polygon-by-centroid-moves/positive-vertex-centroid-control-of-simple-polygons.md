# Can positive vertex-centroid moves connect simple polygons of the same orientation?

Let $P=(p_1,\ldots,p_n)$ and $Q=(q_1,\ldots,q_n)$ be simple labeled planar $n$-gons, with $n\geq 3$, the same orientation, and straight angles allowed. For a chosen vertex $p_i$, let

$$
c_i(P)=\frac{1}{n-1}\sum_{j\neq i}p_j
$$

be the mean of the other vertices. A positive vertex-centroid move fixes every other vertex and moves $p_i$ along the straight segment to

$$
p_i'=c_i(P)+\lambda\bigl(p_i-c_i(P)\bigr)
$$

for some $\lambda>0$. It is inward when $0<\lambda<1$ and outward when $\lambda>1$.

Must a finite sequence of positive moves take $P$ exactly to $Q$, while every intermediate configuration along every segment remains a simple polygon? Separately, if the target is required only up to translation and positive scaling, can the execution use inward moves only, and can it use outward moves only? Taking $Q$ regular gives the corresponding simple-polygon regularization questions.

## Depends on

- [Centroid](../../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/centroid.md), for $c_i(P)$.
- [Simple polygon boundary](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/is-simple-polygon.md), for the starting, target and intermediate polygons.

## Proof depends on

The questions do not assume an answer.

## Remarks

**The source's claims beyond the statement above.** Guan, arXiv:2607.22981v3, Section 1, Results, states: “For both centroids, orientation is the only obstruction to exact control between simple polygons and to shape control under one-sided motion.” Theorem 1 gives the positive, inward-only and outward-only formulations. The source is an unrefereed preprint.

## Sources

- [The Open Problems Project, problem 60](https://topp.openproblem.net/p60), Statement, for the vertex-centroid regularization question.
- Yongjie Guan, [*Exact Reachability under Vertex- and Area-Centroid Control*](https://arxiv.org/html/2607.22981v3), arXiv:2607.22981v3 (October 23, 2026), Section 1, Model and Theorem 1, for the labeled simple-polygon model, positive moves, simple intermediate paths and the one-sided variants.
