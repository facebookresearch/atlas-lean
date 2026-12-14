# Total curvature of a polygonal line

Let $n\geq1$ be an integer, and let $\sigma$ be a polygonal line in $\mathbb R^3$ with consecutive vertices $z_0,\ldots,z_n$ and nonzero edges $z_i-z_{i-1}$ for $1\leq i\leq n$. Write

$$
x_i=\frac{z_i-z_{i-1}}{\lVert z_i-z_{i-1}\rVert},
\qquad 1\leq i\leq n.
$$

For $1\leq i<n$, let $\xi_i$ be the angle between $x_i$ and $x_{i+1}$. The total curvature defined by inscribed polygonal lines satisfies

$$
\operatorname{TotCurv}\sigma=\sum_{i=1}^{n-1}\xi_i.
$$

The sum is over interior joints of the open polygonal line. For a line with one edge it is an empty sum, equal to zero.

## Depends on

- [Total curvature by inscribed polygonal lines](polygonal-total-curvature.md)
- [Real three-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)

## Proof depends on

- [Bounding the angle between two vectors via a third](../../euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/triangle-inequality-for-angles/bounding-the-angle-between-two-vectors-via-a-third.md)

## Sources

- N. Lebedeva and A. Petrunin, *On the total curvature of minimizing geodesics on convex surfaces*, St. Petersburg Math. J. (2017), [doi:10.1090/spmj/1485](https://doi.org/10.1090/spmj/1485). Passage locator: [arXiv:1511.07911v3](https://arxiv.org/pdf/1511.07911v3), §2, “Total curvature”, PDF p. 2:

> Note that for a polygonal line σ, its total curvature coincides with the sum
> of its exterior angles.

- I. Bárány, K. Kuperberg and T. Zamfirescu, *Total curvature and spiralling shortest paths*, Discrete Comput. Geom. 30 (2003), 167–176, [doi:10.1007/s00454-003-0001-z](https://doi.org/10.1007/s00454-003-0001-z). Passage locator: [arXiv:math/0301338](https://arxiv.org/pdf/math/0301338), §2, PDF p. 2, for $x_i$, $\xi_i$, and the sum over $1\leq i<n$.
