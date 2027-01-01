# Convex surfaces and their convergence

A *convex surface* in $\mathbb R^3$ is a set $\Sigma = \partial K$, where $K \subset \mathbb R^3$ is a closed [convex set](../convex-set.md) with nonempty interior; it is *closed* if $K$ is compact. A smooth convex surface is *strongly convex* if both of its principal curvatures are positive at every point. A convex surface carries the [induced length distance](../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md) $d_\Sigma$ of the Euclidean distance, and a *minimizing geodesic* of $\Sigma$ is a [geodesic segment](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md) of $(\Sigma, d_\Sigma)$, a shortest path of $\Sigma$ parametrized by arc length.

For a closed set $\Sigma \subset \mathbb R^3$ let $\operatorname{dist}_\Sigma(x) = \inf\{|x - y| : y \in \Sigma\}$ be the distance from $x \in \mathbb R^3$ to $\Sigma$. Closed sets $\Sigma_n \subset \mathbb R^3$ *converge* to a closed set $\Sigma_\infty \subset \mathbb R^3$ if $\operatorname{dist}_{\Sigma_n}(x) \to \operatorname{dist}_{\Sigma_\infty}(x)$ as $n \to \infty$ for every $x \in \mathbb R^3$.

The page reads a *geodesic* of a convex surface, a term the source uses without definition, as a curve parametrized by arc length each point of whose domain has a neighbourhood on which the curve is a minimizing geodesic.

## Depends on

- [Convex set](../convex-set.md)
- [Induced length distance](../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md)
- [Geodesic segment](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)

## Proof depends on

None.

## Sources

- N. Lebedeva and A. Petrunin, *On the total curvature of minimizing geodesics on convex surfaces*, St. Petersburg Math. J. 29 (2018), no. 1, 139–153, doi:[10.1090/spmj/1485](https://doi.org/10.1090/spmj/1485) (not read; unverified); read in arXiv:1511.07911v3, whose numbering and pages are used, <https://arxiv.org/abs/1511.07911v3>: §2, the convergence of closed sets, convex surfaces, closed convex surfaces and strongly convex surfaces, p. 3.
