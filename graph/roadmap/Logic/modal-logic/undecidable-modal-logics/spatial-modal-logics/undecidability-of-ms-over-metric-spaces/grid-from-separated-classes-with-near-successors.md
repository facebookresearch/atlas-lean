# A grid from separated classes of points with near successors

Let $(X,d)$ be a [metric space](../../is-metric.md), let $N\ge1$, and let $S_{i,j}\subseteq X$ be sets with indices $i,j\in\mathbb Z/N\mathbb Z$. The sets may overlap. Suppose that for all $i,j$:

- two different points of $S_{i,j}$ have a distance of at least $4$;
- every $x\in S_{i,j}$ has a point $y\in S_{i+1,j}$ with $0<d(x,y)<1$ and a point $z\in S_{i,j+1}$ with $0<d(x,z)<1$.

Then:

1. For every $x\in S_{i,j}$ the points $y$ and $z$ are unique. Write $y=r_{i,j}(x)$ and $z=u_{i,j}(x)$.
2. $u_{i+1,j}(r_{i,j}(x))=r_{i,j+1}(u_{i,j}(x))$ for every $x\in S_{i,j}$: the two ways to the diagonal neighbour end in the same point.
3. For every $x_0\in S_{0,0}$ there is exactly one map $g:\mathbb N\times\mathbb N\to X$ with $g(0,0)=x_0$ such that for all $m,n$ the point $g(m,n)$ lies in $S_{m,n}$, with the indices read modulo $N$, and $0<d(g(m,n),g(m+1,n))<1$ and $0<d(g(m,n),g(m,n+1))<1$.

## Depends on

- [Is Metric](../../is-metric.md)

## Proof depends on

- [Is Metric](../../is-metric.md), only for symmetry and the triangle inequality

## Related topics

- [Colour classes of a scaled grid](colour-classes-of-a-scaled-grid.md), for sets that satisfy the hypotheses
- [A model of the tiling formula on a space with the triangle inequality gives a tiling of ℕ × ℕ](triangle-inequality-models-give-tilings.md), for a grid of closed discs in a space whose distance need not be symmetric

## Expansion

Compare the lemma with the way in which the survey cited below enforces the grid by the centres of punctured discs.

## Sources

- R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, *Spatial logic + temporal logic = ?*, in M. Aiello, I. Pratt-Hartmann and J. van Benthem (eds.), *Handbook of Spatial Logics*, Springer, 2007, pp. 497–564, <https://doi.org/10.1007/978-1-4020-5587-4_9>; in the authors' copy Section 3.3, p. 27: background, for a grid enforced by punctured discs.
- The lemma and its proof are derived here.
