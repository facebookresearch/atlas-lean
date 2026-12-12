# The vertex-centroid move

Let $P=(p_1,\dots,p_n)$ be a labeled planar configuration of $n\ge3$ points. A **vertex-centroid move** acts on one vertex $p_i$ and leaves the others fixed: writing $c_i$ for the arithmetic mean of the other vertices, the moved vertex travels along the line through $p_i$ and $c_i$ to $c_i+\lambda(p_i-c_i)$ for a real $\lambda$. Equivalently, it travels along the line through $p_i$ and the centroid of all $n$ vertices, which lies on that same line. The centroid is recomputed before the next move.

A nonconstant move is **positive** when $\lambda>0$, that is, when the vertex stays on its side of $c_i$; it is **inward** when $0<\lambda<1$ and **outward** when $\lambda>1$.

When the chosen vertex already equals the centroid, the line is undefined and a convention is needed. Under the **immobile convention** such a vertex cannot move; under the **permissive convention** it may depart in any direction.

The area-centroid variant is a different rule: it moves a vertex along the flow toward or away from the area centroid of the enclosed region, recomputed throughout the motion, and is not a slide along a line fixed at the start.

## Depends on

- [Centroid](../../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/centroid.md), for the arithmetic mean of the current vertex positions.

## Sources

- [The Open Problems Project, problem 60](https://topp.openproblem.net/p60), for the regularization question.
- Yongjie Guan, [*Exact Reachability under Vertex- and Area-Centroid Control*](https://arxiv.org/html/2607.22981v3), arXiv:2607.22981v3 (October 23, 2026), Section 1, the Model with equation (1), which defines the move and calls it positive when $\\lambda>0$, and the immobile and permissive conventions for a vertex at the centroid. The source is an unrefereed preprint.
