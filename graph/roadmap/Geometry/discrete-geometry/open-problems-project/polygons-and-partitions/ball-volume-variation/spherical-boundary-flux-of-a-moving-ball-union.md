# Spherical boundary flux of a moving-ball union

Fix $m\ge 2$ and $N\ge 1$. Let $c_i(t)\in\mathbb R^m$ be smooth center motions on an open interval $I$, and let $r_i>0$ be fixed. Write $B_i(t)$ for the closed ball with center $c_i(t)$ and radius $r_i$, $U(t)=\bigcup_i B_i(t)$, and $V(t)=\operatorname{Vol}_m(U(t))$. Let $t_0\in I$ be a time at which the balls $B_i(t_0)$ are pairwise distinct as sets. For each $i$, let $F_i=\partial B_i(t_0)\cap\partial U(t_0)$ be the exposed spherical patch, $n_i$ the outward unit normal of the sphere $\partial B_i(t_0)$, and $\mu_i$ the $(m-1)$-dimensional area measure induced by the Euclidean metric on that sphere. Then $V$ is differentiable at $t_0$ and

$$
V'(t_0)=\sum_{i=1}^N\int_{F_i}\langle n_i(x),c_i'(t_0)\rangle\,d\mu_i(x).
$$

## Depends on

- [Euclidean volume](../../../../convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md), together with the induced area measure on each sphere.

## Proof depends on

- [Shell estimate and tangent motion for a moving-ball union](shell-estimate-and-tangent-motion-for-a-moving-ball-union.md).
- The Gauss–Ostrogradskii divergence theorem in $\mathbb R^{m+1}$ on compact domains with piecewise smooth boundary, and change of variables for the lateral surface of a linearly moving sphere.
- [Dominated convergence for integrals](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), after translating the exposed patches onto fixed spheres.

## Expansion

Record the regularity and surface change of variables of the spacetime union for affine center motions. The slab flux identity uses top and bottom volumes at the same two times as the endpoints of its flux integral. To pass to the instantaneous flux, make explicit the surface-null sphere intersections at a time of distinct balls and the resulting continuity of the exposure integrals. The distinct-ball hypothesis here is weaker than the distinct-center hypothesis of the wall formula: concentric balls with different radii are allowed.

## Sources

- B. Csikós, [*On the Volume of the Union of Balls*](https://link.springer.com/content/pdf/10.1007/PL00009395.pdf), *Discrete Comput. Geom.* 20 (1998), 449–461, §1, p. 449, for the boundary notation; §2, pp. 451–452, Theorem 2.3, equations (1) and (2), and the proof.
