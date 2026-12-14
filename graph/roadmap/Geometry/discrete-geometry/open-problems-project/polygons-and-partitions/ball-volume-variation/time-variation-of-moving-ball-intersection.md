# Time variation of a moving-ball intersection

Let $m\ge 2$ and $N\ge 1$. Let $c(t)$ be a smooth (infinitely differentiable) motion in $\mathbb R^m$ on $0\le t\le 1$, with pairwise distinct centers throughout and fixed positive radii $r_i$. Fix a time $0<t<1$ at which every nonempty closed farthest-point power cell has nonempty interior in $\mathbb R^m$. Write $V(t)$ for the $m$-dimensional volume of the common intersection of the closed balls with centers $c_i(t)$ and radii $r_i$, and $d_{ij}(t)=\|c_i(t)-c_j(t)\|$. Then the time derivative at that time is

$$
V'(t)=-\sum_{1\le i<j\le N} d_{ij}'(t)\,\operatorname{Vol}_{m-1}\!\bigl(W_{ij}^{+}(c_i(t),r_i)\bigr),
$$

where $W_{ij}^{+}$ is evaluated for the cells at time $t$ and the measure is Euclidean volume in the equal-power hyperplane.

## Depends on

- [Euclidean volume](../../../../convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md), in the ambient space and in the wall hyperplanes.
- [Truncated walls of power cells](truncated-walls-of-power-cells.md), for the farthest-point walls.

## Proof depends on

- [Outward normals at the walls of truncated power cells](outward-normals-at-power-cell-walls.md), for the sign of the wall terms through the farthest-point outward normal.
- The boundary-flux formula for the derivative of the volume of the intersection of the moving balls, as in Csikós's argument for unions.
- The divergence theorem for the constant field $c_i'(t)$ on each truncated farthest-point cell $C_i^{+}(r_i)$, whose boundary consists of its part on the sphere $S(c_i,r_i)$ and the walls $W_{ij}^{+}(c_i,r_i)$, which turns the spherical boundary integrals of the flux formula into wall integrals, as in Csikós's proof of Theorem 4.1 for unions, which applies it to the cell and the constant field $x_i'(t_0)$.

## Expansion

A good expansion adds a page for the boundary-flux formula for an intersection of moving balls from a source that states it, separates the divergence-theorem conversion of the spherical boundary integrals into the wall sum, and settles the wall convention at times when a nonempty farthest-point cell has empty interior, where the source's unrestricted statement of the formula cannot be used (see [issue #43955](https://github.com/facebookresearch/atlas-lean/issues/43955)).

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §3, pp. 225–226, for the wall definitions and property (iv); §5, pp. 227–228, Theorem 2, second display and the sign in its proof. The statement here treats the case where every nonempty farthest-point cell has nonempty interior.
- B. Csikós, [*On the Volume of the Union of Balls*](https://link.springer.com/content/pdf/10.1007/PL00009395.pdf), *Discrete Comput. Geom.* 20 (1998), 449–461, journal PDF: §2, Theorem 2.3 and equation (1), the boundary-flux formula for unions; §4, pp. 453–454, Theorem 4.1 and its proof, where the divergence theorem on each cell for the constant field $x_i'(t_0)$ turns the spherical boundary integral into the wall integrals, equation (4).
