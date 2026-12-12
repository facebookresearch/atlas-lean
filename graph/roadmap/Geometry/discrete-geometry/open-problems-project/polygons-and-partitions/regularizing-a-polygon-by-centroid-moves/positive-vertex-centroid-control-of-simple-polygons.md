# Can positive vertex-centroid moves regularize a simple polygon while preserving simplicity?

Let $P=(p_1,\ldots,p_n)$ be a simple labeled planar $n$-gon, with $n\geq 3$ and straight angles allowed. For a chosen vertex $p_i$, let

$$
c_i(P)=\frac{1}{n-1}\sum_{j\neq i}p_j
$$

be the mean of the other vertices. A positive vertex-centroid move fixes every other vertex and moves $p_i$ along the straight segment to

$$
p_i'=c_i(P)+\lambda\bigl(p_i-c_i(P)\bigr)
$$

for some $\lambda>0$. It is inward when $0<\lambda<1$ and outward when $\lambda>1$.

Is there a finite sequence of positive moves taking $P$ to a nondegenerate regular $n$-gon with the labels in cyclic order, while every intermediate configuration along every segment remains a simple polygon?

## Depends on

- [Centroid](../../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/centroid.md), for $c_i(P)$.
- [Simple polygon boundary](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/is-simple-polygon.md), for the starting, target and intermediate polygons.

## Proof depends on

The question does not assume an answer.

## Remarks

**The source's claims beyond the statement above.** Guan, arXiv:2607.22981v3, Section 1, Theorem 1, states: “Theorem 1 (Exact polygon control). Let $P$ and $Q$ be simple labeled $n$-gons. For the vertex-centroid system and for the area-centroid system, the following are equivalent: (i) $P$ and $Q$ have the same orientation. (ii) A finite execution through simple polygons takes $P$ exactly to $Q$; vertex-centroid moves are positive, and area-centroid flows may run in either direction. (iii) For each direction, inward or outward, a finite execution through simple polygons using only moves in that direction takes $P$ to $aQ+b\mathbf 1^{\mathsf T}$ for some $a>0$ and $b\in\mathbb R^2$.” The source is an unrefereed preprint.

## Sources

- [The Open Problems Project, problem 60](https://topp.openproblem.net/p60), Statement, for the vertex-centroid regularization question.
- Yongjie Guan, [*Exact Reachability under Vertex- and Area-Centroid Control*](https://arxiv.org/html/2607.22981v3), arXiv:2607.22981v3 (October 23, 2026), Section 1, Model and Theorem 1, for the labeled simple-polygon model, positive moves, simple intermediate paths and the one-sided variants.
