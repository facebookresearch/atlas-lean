# Wall balance for a truncated Dirichlet–Voronoi cell

Fix $m\ge 2$, $N\ge 1$, pairwise distinct centers $c_i\in\mathbb R^m$, and positive radii $r_i$. Let $B_i$ be the corresponding closed balls, $U=\bigcup_i B_i$, and $F_i=\partial B_i\cap\partial U$. On $\partial B_i$ let $n_i$ be the outward unit normal and $\mu_i$ the induced $(m-1)$-dimensional area measure. Use the truncated cells $D_i$ and walls $\widetilde W_{ij}=D_i\cap D_j$ defined from the closures of the strict power-minimum regions. For each $i$ and each vector $v_i\in\mathbb R^m$,

$$
\int_{F_i}\langle n_i(x),v_i\rangle\,d\mu_i(x)
=\sum_{j\ne i}\left\langle\frac{c_i-c_j}{\|c_i-c_j\|},v_i\right\rangle
\operatorname{Vol}_{m-1}(\widetilde W_{ij}).
$$

Here each wall is measured within its equal-power hyperplane. Empty walls and walls of dimension less than $m-1$ contribute zero.

## Depends on

- [Csikós’s Dirichlet–Voronoi walls](csikos-dirichlet-voronoi-walls.md), with closure taken after strict minimization, not by replacing the strict inequalities with weak ones.
- [Euclidean volume](../../../../convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md), together with the induced area measure on each sphere.

## Proof depends on

- The Gauss–Ostrogradskii divergence theorem in $\mathbb R^m$ on the full-dimensional truncated cells, applied to a constant vector field.
- The decomposition of their boundaries into exposed sphere portions and actual pairwise wall facets, up to sets of surface measure zero, and the outward-normal calculation from the equal-power inequality.

## Expansion

Record the boundary decomposition and its degenerate cases: exclude inactive labels before counting wall facets, handle truncations of empty interior, and identify the exposed spherical patch only up to surface-null seams. The outward normal from cell $i$ towards cell $j$ is $(c_j-c_i)/\|c_j-c_i\|$; equation (4) uses the opposite vector because the wall flux is moved to the other side of the divergence identity.

## Sources

- B. Csikós, [*On the Volume of the Union of Balls*](https://link.springer.com/content/pdf/10.1007/PL00009395.pdf), *Discrete Comput. Geom.* 20 (1998), 449–461, §3, p. 453, for the strict-region closures and walls; §4, pp. 453–454, for the outward normal, the cell divergence argument, and equation (4). The fixed-configuration statement with arbitrary $v_i$ reads (4) at the time of an affine motion with these velocities.
