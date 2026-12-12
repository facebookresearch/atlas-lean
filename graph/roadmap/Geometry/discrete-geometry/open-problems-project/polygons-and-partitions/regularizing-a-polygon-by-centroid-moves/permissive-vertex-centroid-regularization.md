# Regularizing labeled configurations under the permissive convention

Let $P=(p_1,\ldots,p_n)$ be an arbitrary labeled configuration of $n\geq 3$ points in the plane; points may coincide, and no polygonal path is required to be simple. For a chosen index $i$, let

$$
c_i(P)=\frac{1}{n-1}\sum_{j\neq i}p_j.
$$

When $p_i\neq c_i(P)$, a vertex-centroid move fixes every other point and replaces $p_i$ by

$$
p_i'=c_i(P)+\lambda\bigl(p_i-c_i(P)\bigr)
$$

for some $\lambda\in\mathbb R$, following the straight segment between the two positions. Under the permissive convention, when $p_i=c_i(P)$ at the start, that point may instead depart along any straight line while every other point remains fixed.

Can every such labeled configuration, including a collinear configuration or one in which all points coincide, be taken by finitely many moves to a nondegenerate regular $n$-gon with the labels in cyclic order?

## Depends on

- [Centroid](../../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/centroid.md), for $c_i(P)$.

## Proof depends on

The question does not assume an answer.

## Remarks

**The source's claims beyond the statement above.** Guan, arXiv:2607.22981v3, Corollary 2, states: “Under the permissive convention, every labeled planar configuration of $n$ points can be made regular.” The source is an unrefereed preprint.

## Sources

- [The Open Problems Project, problem 60](https://topp.openproblem.net/p60), Statement, for the vertex-centroid regularization question.
- Yongjie Guan, [*Exact Reachability under Vertex- and Area-Centroid Control*](https://arxiv.org/html/2607.22981v3), arXiv:2607.22981v3 (October 23, 2026), Section 1, Model and Corollary 2, for arbitrary labeled configurations and the permissive convention.
