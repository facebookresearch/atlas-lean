# Coning a truncated power cell from its center

Let $N\ge 1$ and take pairwise distinct centers $c_1,\ldots,c_N$ in $\mathbb R^m$, $m\ge 2$, with positive radii $r_1,\ldots,r_N$ as the power weights. Fix a site $i$, a sign, and a truncation radius $\rho>0$, and let

$$
K=C_i^{\pm}\cap B(c_i,\rho)
$$

be the truncated cell, and suppose it has nonempty interior, so that it is a convex body. The set $K$ can have empty interior, since the cell may be lower-dimensional or may miss the ball, because $c_i$ need not lie in its own cell; there is then nothing to compute. Let $\Sigma=C_i^{\pm}\cap S(c_i,\rho)$ be its spherical part. Write $\operatorname{vol}_{m-1}$ for the $(m-1)$-dimensional Hausdorff measure normalized to agree with Lebesgue measure on affine subspaces of dimension $m-1$,

$$
\operatorname{vol}_{m-1}=\frac{\omega_{m-1}}{2^{m-1}}\,\mu_H^{m-1},
$$

where $\mu_H^{m-1}$ is the [Hausdorff measure](../../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md), defined by the covers with $c(t)=(\operatorname{diam}t)^{m-1}$ and without a normalizing factor, and $\omega_k$ is the volume of the unit ball of $\mathbb R^k$; on the unit sphere of $\mathbb R^3$ it is the surface area, $4\pi$.

The cell lies in a closed half-space of each equal-power hyperplane $H_{ij}$, $j\neq i$. Different labels $j$ can give the same hyperplane; let $\mathcal H_i$ be the set of the *distinct* hyperplanes among the $H_{ij}$. All labels $j$ with the same $H_{ij}=H$ give the same half-space of $H$, since otherwise the cell would lie in $H$ and $K$ would have empty interior. For $H\in\mathcal H_i$ let $n_H$ be the unit normal of $H$ pointing out of this half-space, and for $x\in H$ let

$$
h_H=\langle x-c_i,n_H\rangle ;
$$

the value does not depend on the choice of $x$ in $H$: it is the signed distance from $c_i$ to $H$, positive when $c_i$ lies in the open half-space that contains the cell, zero when $c_i\in H$, and negative when $c_i$ lies strictly outside it. The [truncated wall](truncated-walls-of-power-cells.md) $W_{ij}^{\pm}(c_i,\rho)$ equals $K\cap H_{ij}$ (a point of $C_i^{\pm}\cap H_{ij}$ has the same power for $i$ and $j$, hence lies in $C_j^{\pm}$ as well), so it is the same set for every label $j$ with $H_{ij}=H$, and the identity cones over that set once; it is empty or lower-dimensional when $H$ carries no facet of $K$.

**Theorem.** The volume of the truncated cell is the sum of the cones over the pieces of its boundary from $c_i$, one cone for each distinct equal-power hyperplane:

$$
\operatorname{vol}_m(K)=\frac1m\Bigl(\sum_{H\in\mathcal H_i}h_H\operatorname{vol}_{m-1}(K\cap H)+\rho\operatorname{vol}_{m-1}(\Sigma)\Bigr).
$$

Each term is the volume of the cone from $c_i$ over the piece, counted with the sign of $h_H$: a wall with $c_i$ on the outer side of its hyperplane contributes negatively.

## Depends on

- [Truncated walls of power cells](truncated-walls-of-power-cells.md).
- [Nearest-point power cells](../../../../../ComputerScience/computational-geometry/voronoi-diagrams/power-diagram.md), including the equal-power hyperplane.
- [Farthest-point power cell](farthest-point-power-cell.md).
- [Euclidean volume](../../../../convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md), for $\operatorname{vol}_m$.
- [Hausdorff measure](../../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md), for $\operatorname{vol}_{m-1}$ on the walls and the spherical piece.

## Proof depends on

- [Volume of a convex body from its support function and surface area measure](../../../../convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/mixed-volumes-and-aleksandrov-fenchel/volume-from-the-support-function-and-surface-area-measure.md), applied to $K-c_i$.
- [Faces of a power cell](faces-of-a-power-cell.md), for the part of the boundary lying in two hyperplanes, which has dimension at most $m-2$.

## Proof sketch

The boundary of $K$ is the union of $\Sigma$ and the pieces $K\cap H$, $H\in\mathcal H_i$; two of these pieces meet in a set of dimension at most $m-2$. The boundary form of the volume formula for the convex body $K-c_i$ reads $\operatorname{vol}_m(K)=\frac1m\int_{\partial K}\langle x-c_i,u_x\rangle\,dx$, with $u_x$ the outer unit normal at $x$. On $K\cap H$ the outer normal is $n_H$, so the integrand is the constant $h_H$; on $\Sigma$, away from the hyperplanes, it is $(x-c_i)/\rho$, so the integrand is $\rho$. Equivalently, apply the divergence theorem to the field $x\mapsto x-c_i$, whose divergence is the constant $m$. Each hyperplane contributes once, whatever number of labels $j$ give it.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §6, p. 229: "The volume of the truncated Voronoi cells $C_i(r_i(s))$ and $C^i(r_i(s))$ are obtained from the volume of the spherical ball of radius $r_i(s)$ by removing or adding the volumes of the regions obtained by coning over the walls $W_{ij}(p_i(t),r_i(s))$ or $W^{ij}(p_i(t),r_i(s))$ from the point $p_i(t)$."; and §3, p. 226, property (iv), the direction of the outward normal at a wall.
- R. J. Gardner, [*The Brunn–Minkowski inequality*](https://doi.org/10.1090/S0273-0979-02-00941-2), *Bull. Amer. Math. Soc.* 39 (2002), 355–405, §6, p. 366, equations (18) and (19), for the formula the identity is read off, as stated on the page linked under Proof depends on; and §2, p. 358, for the normalization: "Lebesgue $k$-dimensional measure $V_k$ in $\mathbb R^n$, $k=1,\ldots,n$, can be identified with $k$-dimensional Hausdorff measure in $\mathbb R^n$." The constant $\omega_{m-1}/2^{m-1}$ is the standard one for that identification, as is checked by hand for $m-1=1$ and $m-1=2$ (the isodiametric inequality); it is not taken from a source read here.
