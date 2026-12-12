# Regularizing labeled configurations under the immobile convention

Let $P=(p_1,\ldots,p_n)$ be an arbitrary labeled configuration of $n\geq 3$ points in the plane; points may coincide, and no polygonal path is required to be simple. For a chosen index $i$, let

$$
c_i(P)=\frac{1}{n-1}\sum_{j\neq i}p_j.
$$

A vertex-centroid move fixes every other point and replaces $p_i$ by

$$
p_i'=c_i(P)+\lambda\bigl(p_i-c_i(P)\bigr)
$$

for some $\lambda\in\mathbb R$, following the straight segment between the two positions. Under the immobile convention, if $p_i=c_i(P)$ at the start, the move is the identity. A move is inward when $0<\lambda<1$ and outward when $\lambda>1$.

Can a finite sequence of these moves take $P$ to a nondegenerate regular $n$-gon, with the labels in cyclic order, if and only if $P$ is not collinear? When $P$ is not collinear, can this be done using inward moves only, and can it be done using outward moves only?

## Depends on

- [Centroid](../../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/centroid.md), for $c_i(P)$.

## Proof depends on

The questions do not assume an answer.

## Remarks

**The source's claims beyond the statement above.** Guan, arXiv:2607.22981v3, Corollary 2, states: “For vertex-centroid moves with $n\geq 3$, a labeled planar configuration of $n$ points can be made regular under the immobile convention if and only if it is not collinear; in that case, inward-only moves suffice, as do outward-only moves.” The source is an unrefereed preprint.

## Sources

- [The Open Problems Project, problem 60](https://topp.openproblem.net/p60), Statement, for the vertex-centroid regularization question.
- Yongjie Guan, [*Exact Reachability under Vertex- and Area-Centroid Control*](https://arxiv.org/html/2607.22981v3), arXiv:2607.22981v3 (October 23, 2026), Section 1, Model and Corollary 2, for arbitrary labeled configurations, the immobile convention and the one-sided variants.
