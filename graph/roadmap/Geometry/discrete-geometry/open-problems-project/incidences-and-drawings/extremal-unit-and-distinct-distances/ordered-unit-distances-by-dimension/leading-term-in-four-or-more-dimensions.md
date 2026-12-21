# Leading term for ordered unit-distance pairs in four or more dimensions

Fix an integer $d\ge4$ and put $p=\lfloor d/2\rfloor$. For the maximum $f_d(n)$ of the number of ordered pairs at Euclidean distance one among $n$ distinct points of $\mathbb{R}^d$,

$$
f_d(n)=\left(1-\frac{1}{p}\right)n^2+o(n^2)
\qquad\text{as } n\to\infty.
$$

The error term is for fixed $d$. This is a leading asymptotic term, not an exact formula for finite $n$.

## Depends on

- [Maximum number of ordered unit-distance pairs](maximum-ordered-unit-distance-pairs.md): the definition of $f_d(n)$. Swanepoel counts unordered pairs; each such pair contributes two to the ordered count.

## Proof depends on

- The Lenz construction reported by Swanepoel: put points on $p$ circles of radius $1/\sqrt{2}$ in pairwise orthogonal two-dimensional linear subspaces with a common center. Every pair on different circles is at unit distance. The [two-circle construction](../unit-distance-pairs-from-two-orthogonal-circles.md) gives the $p=2$ instance of this lower bound.
- Erdős's exclusion of the complete $(p+1)$-partite graph with three vertices in each class as a unit-distance graph in $\mathbb R^d$, as reported by Swanepoel. Apply the [Erdős–Stone theorem](../../../../../../GraphTheory/extremal-graph-theory/turan-problems-for-cliques/erd-s-stone-theorem/eventually-complete-equipartite-graph-is.md) with $r=p$ and three vertices per class.

## Expansion

- Prove that if $p$ circles of radius $1/\sqrt{2}$ centred at the origin lie in pairwise orthogonal two-dimensional linear subspaces of $\mathbb R^d$, then any two points on different circles are at distance one (used without proof in Swanepoel, 2007, arXiv:0707.0213v1, §1.1, p. 1, citing P. Erdős, “On sets of distances of n points in Euclidean space”, 1960).
- Prove that choosing $n/p+O(1)$ of $n$ points on each of these circles gives at least $\frac{p-1}{2p}n^2-O(1)$ unordered pairs at distance one (stated without proof in Swanepoel, 2007, arXiv:0707.0213v1, §1.1, p. 1).
- Prove that the complete $(p+1)$-partite graph with three vertices in each class does not occur as a unit-distance graph in $\mathbb R^d$ (used without proof in Swanepoel, 2007, arXiv:0707.0213v1, §1.1, pp. 1–2, citing P. Erdős, “On sets of distances of n points in Euclidean space”, 1960).
- Prove that for every $\varepsilon>0$ there is $n_0$ such that every graph on $n\ge n_0$ vertices with no subgraph isomorphic to the complete $(p+1)$-partite graph with three vertices in each class has fewer than $\left(1-\frac{1}{p}+\varepsilon\right)\frac{n^2}{2}$ edges ([Erdős–Stone theorem](../../../../../../GraphTheory/extremal-graph-theory/erd-s-stone-theorem/eventually-complete-equipartite-graph-is.md)).
- Prove that $f_d(n)$ is twice the maximum number of unordered pairs at distance one among $n$ distinct points of $\mathbb R^d$ (not covered in Swanepoel, 2007, arXiv:0707.0213v1, §1.1).

## Sources

- K. J. Swanepoel, [*Unit distances and diameters in Euclidean spaces*](https://doi.org/10.1007/s00454-008-9082-x), *Discrete & Computational Geometry* 41 (2009), 1–27, §1.1, pp. 1–2; [author's manuscript](https://arxiv.org/abs/0707.0213v1). This section credits the circle construction to Lenz and gives Erdős's argument for the leading term.
- arXiv:0707.0213v1 (2007), read; published as K. J. Swanepoel, *Unit distances and diameters in Euclidean spaces*, Discrete Comput. Geom. 41 (2009), 1–27.
