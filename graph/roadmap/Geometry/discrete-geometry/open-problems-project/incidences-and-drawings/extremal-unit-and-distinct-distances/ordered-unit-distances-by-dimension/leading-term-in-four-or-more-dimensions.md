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

Separate the lower bound from balanced placement on the circles, the exclusion of the complete multipartite subgraph, and the application of Erdős–Stone. Apply the graph bound to unordered edges before converting to ordered pairs.

## Sources

- K. J. Swanepoel, [*Unit distances and diameters in Euclidean spaces*](https://doi.org/10.1007/s00454-008-9082-x), *Discrete & Computational Geometry* 41 (2009), 1–27, §1.1, pp. 1–2; [author's manuscript](https://arxiv.org/abs/0707.0213v1). This section credits the circle construction to Lenz and gives Erdős's argument for the leading term.
