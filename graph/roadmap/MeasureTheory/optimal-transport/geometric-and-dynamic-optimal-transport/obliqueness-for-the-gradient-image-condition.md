# Obliqueness at corresponding boundary points

Let $U,V\subseteq\mathbb R^n$ be bounded convex domains with $C^{1,1}$ boundaries. Let $u$ be a convex solution of

$$
\det D^2u=h\quad\text{in }U,\qquad \nabla u(U)=V.
$$

Here $h$ is positive and continuous on $\overline U$, with $\int_U h\,dx=|V|$ for Lebesgue volume $|V|$. The transport problem has source density $h$ and target density one.

Suppose $0\in\partial U$ and $\nabla u(0)=0\in\partial V$, using the boundary value of the gradient. If $\nu_U,\nu_V$ denote the inward unit normals, there is a constant $c>0$ such that

$$
\nu_U(0)\cdot\nu_V(\nabla u(0))\ge c.
$$

## Depends on

- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/ck-and-holder-boundary-regularity-on-rn.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Aleksandrov solution of the Monge–Ampère equation](aleksandrov-solution.md)
- [Monge's optimal transport problem and Kantorovich relaxation](monge-optimal-transport-problem.md)

## Proof depends on

- [Centered section at a boundary point](centered-boundary-section.md)
- [John's theorem and Banach–Mazur distance to the Euclidean ball](../../../Geometry/convex-geometry/convex-bodies/extremal-volume-and-area-bounds/john-dvoretzky-and-santalo/john-theorem-and-banach-mazur-distance.md)

## Expansion

Develop the density of boundary sections and the tangential gradient estimates of §§2–3. Separate the planar argument of §4 from the higher-dimensional rescaling argument of §5.

## Sources

- S. Chen, J. Liu and X.-J. Wang, [*Global regularity for the Monge-Ampère equation with natural boundary condition*](https://arxiv.org/pdf/1802.07518v3), Ann. of Math. 194 (2021), arXiv:1802.07518v3, §1, (1.1)–(1.2), Lemma 1.1, (1.5), pp. 1–3, and §2, p. 4, for the densities.
