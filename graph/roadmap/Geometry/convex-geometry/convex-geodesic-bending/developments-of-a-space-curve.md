# Developments of a space curve

Let $\gamma \colon [0, \ell] \to \mathbb R^3$ be a curve parametrized by arc length.

- Let $p \in \mathbb R^3$ be a point not on $\gamma$. A *development* of $\gamma$ with respect to $p$ is an arc-length parametrized plane curve $\tilde\gamma_p \colon [0, \ell] \to \mathbb R^2$, together with a point $\tilde p \in \mathbb R^2$, such that $|\tilde p - \tilde\gamma_p(t)| = |p - \gamma(t)|$ for every $t \in [0, \ell]$ and the direction from $\tilde p$ to $\tilde\gamma_p(t)$ turns monotonically in $t$, always clockwise or always counterclockwise. It is *convex* (*concave*) in an interval $[a, b] \subseteq [0, \ell]$ if the arc $\tilde\gamma_p|_{[a,b]}$ cuts from the angle with vertex $\tilde p$ spanned by $\tilde\gamma_p(a)$ and $\tilde\gamma_p(b)$ a convex bounded (respectively convex unbounded) domain.
- For a unit vector $u$, a *development* of $\gamma$ in the direction $u$ is an arc-length parametrized plane curve $\tilde\gamma_u \colon [0, \ell] \to \mathbb R^2$, together with a unit vector $\tilde u \in \mathbb R^2$, such that $\langle \tilde u, \tilde\gamma_u(t) \rangle = \langle u, \gamma(t) \rangle$ for every $t \in [0, \ell]$ and the projection of $\tilde\gamma_u(t)$ to the line orthogonal to $\tilde u$ is monotonic in $t$. With $\tilde u$ pointing upwards, $\tilde\gamma_u$ is *concave* (*convex*) in $[a, b]$ if the domain bounded by the arc $\tilde\gamma_u|_{[a,b]}$ and the segment from $\tilde\gamma_u(a)$ to $\tilde\gamma_u(b)$ is convex and lies above (respectively below) that segment.

A development is *locally convex* (*locally concave*) in $[a, b]$ if every $x \in [a, b]$ has a closed neighbourhood $[a', b'] \subseteq [a, b]$ on which the development is convex (respectively concave). The *turn of $\gamma$ in the direction $u$* is $\operatorname{TotCurv}_u \gamma = \operatorname{TotCurv} \tilde\gamma_u$, the [turn](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/total-bending/polygonal-samples.md) of its development in the direction $u$.

The source speaks of *the* development; the page reads this as any development with the properties above. In a direction $u$ these properties determine the development up to an isometry of the plane, so its turn does not depend on the choice.

## Remarks

The source's claims beyond the statement above (§3, pp. 4–5), stated there without proof. The development in the direction $u$ is the limit of the developments with respect to $p$ as $p$ moves off to infinity along a ray with direction $-u$. For every space curve $\gamma$ and unit vector $u$, $\operatorname{TotCurv} \tilde\gamma_u \le \operatorname{TotCurv} \gamma$, and for an orthonormal basis $i, j, k$ of $\mathbb R^3$, $\operatorname{TotCurv} \gamma \le \operatorname{TotCurv} \tilde\gamma_i + \operatorname{TotCurv} \tilde\gamma_j + \operatorname{TotCurv} \tilde\gamma_k$.

## Depends on

- [Measuring bend by sampling a traversal](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/total-bending/polygonal-samples.md)

## Proof depends on

None.

## Sources

- N. Lebedeva and A. Petrunin, *On the total curvature of minimizing geodesics on convex surfaces*, St. Petersburg Math. J. 29 (2018), no. 1, 139–153, doi:[10.1090/spmj/1485](https://doi.org/10.1090/spmj/1485) (not read; unverified); read in arXiv:1511.07911v3, whose numbering and pages are used, <https://arxiv.org/abs/1511.07911v3>: §3, developments with respect to a point and in a direction, with their convexity, p. 4, and the inequalities between turns, p. 5; §4, the notation $\operatorname{TotCurv}_u$, p. 5.
