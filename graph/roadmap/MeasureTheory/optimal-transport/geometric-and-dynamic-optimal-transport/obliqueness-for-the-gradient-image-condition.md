# Obliqueness at corresponding boundary points

Let $U,V\subseteq\mathbb R^n$ be bounded convex domains with $C^{1,1}$ boundaries. Let $u$ be a convex solution of

$$
\det D^2u=h\quad\text{in }U,\qquad \nabla u(U)=V.
$$

Here $h$ is positive and continuous on $\overline U$, with $\int_U h\,dx=|V|$ for Lebesgue volume $|V|$. The transport problem has source density $h$ and target density one.

Write $\nu_U,\nu_V$ for the inward unit normals and use the continuous boundary extension of the gradient. For the fixed problem there is one constant $c>0$ such that for every $x\in\partial U$ the matching point $\nabla u(x)$ belongs to $\partial V$ and

$$
\nu_U(x)\cdot\nu_V(\nabla u(x))\ge c.
$$

## Depends on

- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/ck-and-holder-boundary-regularity-on-rn.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Aleksandrov solution of the Monge–Ampère equation](aleksandrov-solution.md)
- [Monge's optimal transport problem and Kantorovich relaxation](monge-optimal-transport-problem.md)

## Proof depends on

- [Hölder continuity of Brenier maps up to the boundary](boundary-holder-continuity-of-brenier-maps.md)
- [The reverse quadratic transport map is the almost everywhere inverse](reverse-quadratic-transport.md)
- [Continuous equality on a set contained in the closure of its interior](continuous-equality-from-almost-everywhere-equality.md)
- [Invariance of domain for charted spaces](../../../Topology/general-topology/invariance-of-domain/invariance-of-domain-charted-space.md)
- [Centered section at a boundary point](centered-boundary-section.md)
- [John's theorem and Banach–Mazur distance to the Euclidean ball](../../../Geometry/convex-geometry/convex-bodies/extremal-volume-and-area-bounds/john-dvoretzky-and-santalo/john-theorem-and-banach-mazur-distance.md)

## Expansion

Normalize a chosen matching pair at the origin for the local argument. Track the lower bound uniformly over the boundary. Develop the density of boundary sections and the tangential gradient estimates of §§2–3. Separate the planar argument of §4 from the higher-dimensional rescaling argument of §5.

## Sources

- S. Chen, J. Liu and X.-J. Wang, [*Global regularity for the Monge-Ampère equation with natural boundary condition*](https://arxiv.org/pdf/1802.07518v3), Ann. of Math. 194 (2021), arXiv:1802.07518v3, §1, (1.1)–(1.2), Lemma 1.1, (1.5), pp. 1–3, §2, p. 4, for the densities and the normalization at a boundary point, §§4–5 for uniform obliqueness, and §6, p. 36, for its use.
