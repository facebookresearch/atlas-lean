# Coning a truncated power cell from its center

Let $N\ge 1$ and take pairwise distinct centers $c_1,\ldots,c_N$ in $\mathbb R^m$, $m\ge 2$, with positive radii $r_1,\ldots,r_N$ as the power weights. Fix a site $i$, a sign, and a truncation radius $\rho>0$, and let

$$
K=C_i^{\pm}\cap B(c_i,\rho)
$$

be the truncated cell, and suppose it has nonempty interior, so that it is a convex body; a farthest-point cell can be lower-dimensional, and then there is nothing to compute. Its boundary consists of the [truncated walls](truncated-walls-of-power-cells.md) $W_{ij}^{\pm}(c_i,\rho)$, one in each equal-power hyperplane $H_{ij}$ that bounds the cell, together with the spherical part $\Sigma=C_i^{\pm}\cap S(c_i,\rho)$. For $x\in H_{ij}$ let

$$
h_{ij}=\langle x-c_i,n_{ij}\rangle,
$$

where $n_{ij}$ is the outward unit normal of $K$ along that wall; the value does not depend on the choice of $x$ in $H_{ij}$, and it is positive exactly when $c_i$ and the cell lie on the same side of $H_{ij}$, so a cell containing its own center has every $h_{ij}$ positive.

**Theorem.** The volume of the truncated cell is the sum of the cones over the pieces of its boundary from $c_i$:

$$
\operatorname{vol}_m(K)=\frac1m\Bigl(\sum_{j\neq i}h_{ij}\operatorname{vol}_{m-1}\bigl(W_{ij}^{\pm}(c_i,\rho)\bigr)+\rho\operatorname{vol}_{m-1}(\Sigma)\Bigr).
$$

Each term is the volume of the cone from $c_i$ over the piece, counted with the sign of $h_{ij}$: a wall with $c_i$ on the outer side of it contributes negatively.

## Depends on

- [Truncated walls of power cells](truncated-walls-of-power-cells.md).
- [Faces of a power cell](faces-of-a-power-cell.md).
- [Ball volumes with a common squared-radius increment](ball-volumes-with-common-squared-radius-increment.md), for the truncation radii $r_i(s)$ at which this is used.

## Proof sketch

This is the support-function formula $\operatorname{vol}_m(K)=\frac1m\int_{S^{m-1}}h(K-c_i,u)\,dS(K,u)$ for a convex body, read off the two kinds of boundary piece: the surface area measure of $K$ is carried by the walls, where the support function of $K-c_i$ takes the constant value $h_{ij}$, and by the spherical part, where it takes the value $\rho$. Equivalently, apply the divergence theorem to the field $x\mapsto x-c_i$, whose divergence is the constant $m$: the flux through a wall is $h_{ij}$ times its area and through the spherical piece is $\rho$ times its area, the rest of the boundary having dimension at most $m-2$.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §6, p. 229: "The volume of the truncated Voronoi cells $C_i(r_i(s))$ and $\bar C_i(r_i(s))$ are obtained from the volume of the spherical ball of radius $r_i(s)$ by removing or adding the volumes of the regions obtained by coning over the walls $W_{ij}(p_i(t),r_i(s))$ or $\bar W_{ij}(p_i(t),r_i(s))$ from the point $p_i(t)$."
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded edition, Cambridge University Press 2014, equation (5.3): $V(K)=\frac1n\int_{S^{n-1}}h(K,u)\,dS(K,u)$ for a convex body $K$, applied to $K-c_i$, which settles the signed identity above.
