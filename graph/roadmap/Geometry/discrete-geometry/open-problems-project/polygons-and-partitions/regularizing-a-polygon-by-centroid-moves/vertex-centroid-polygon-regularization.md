# Can vertex-centroid moves make a polygon regular?

Given a planar polygon, can a finite sequence of vertex-centroid moves transform it into a regular polygon? Each move acts on one vertex using the arithmetic mean of the current vertex positions. Vertices can be chosen in any order and can move more than once. See the [move rule](README.md#the-move-rule) for the conventions used to describe variants of the question.

## Depends on

- [Centroid](../../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/centroid.md), for the arithmetic mean of the current vertex positions.

## Proof depends on

The question does not assume an answer.

## Expansion

State separately whether the entire motion must remain within simple polygons and whether the moves must be positive. Specify what happens when the chosen vertex is already at the centroid. The area-centroid variant is a different move rule.

## Remarks

Guan, arXiv:2607.22981v3 (October 23, 2026), Section 1: Problem 60 is posed for any labelled configuration in the plane, its points allowed to coincide and the configuration to cross itself, with the motion left unconstrained, the target being a regular $n$-gon, nondegenerate, with $p_{1},\ldots,p_{n}$ in cyclic order. Corollary 2: with vertex-centroid moves and $n\geq 3$, under the immobile convention a labelled plane configuration of $n$ points can be brought to a regular one exactly when it is not collinear, and then moves that only go inward suffice, as do moves that only go outward; under the permissive convention every such configuration can be brought to a regular one. The source is an unrefereed preprint.

## Sources

- [The Open Problems Project, problem 60](https://topp.openproblem.net/p60), for the regularization question.
- Yongjie Guan, [*Exact Reachability under Vertex- and Area-Centroid Control*](https://arxiv.org/html/2607.22981v3), arXiv:2607.22981v3 (October 23, 2026), Section 1, Theorem 1 and Corollary 2.
