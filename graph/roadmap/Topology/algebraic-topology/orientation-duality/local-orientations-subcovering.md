# The subcovering of $M_R$ given by integral local orientations

Let $n\ge 0$ be an integer and let $M$ be a Hausdorff space in which every point has an open neighbourhood homeomorphic to $\mathbb R^n$. Let $R$ be a commutative ring with identity. Write $p\colon\widetilde M\to M$ for the orientation cover and $q\colon M_R\to M$ for the projection of the space of local homology classes with coefficients in $R$. The fibre of $p$ at $x$ consists of the integral local orientations at $x$, and that of $q$ consists of all local homology classes in degree $n$ with coefficients in $R$.

For an open ball $B$ of finite radius in a chart, take the points over $B$ obtained by restricting a single class in degree $n$ relative to $M\setminus B$. These sets generate the two topologies, using integral generators for $\widetilde M$ and arbitrary classes with coefficients in $R$ for $M_R$.

Use the canonical change of coefficients $\theta_x$ to identify $H_n(M,M\setminus\{x\};R)$ with $H_n(M,M\setminus\{x\};\mathbb Z)\otimes_{\mathbb Z}R$ at each $x\in M$. Define

$$
F_R\colon\widetilde M\longrightarrow M_R,\qquad (x,\mu)\longmapsto (x,\mu\otimes 1).
$$

Give $M_1=F_R(\widetilde M)$ the subspace topology. Its fibre at $x$ consists of the classes $\pm\mu_x\otimes 1$ for either generator $\mu_x$ of the integral local homology group.

The map $F_R$ is continuous, and $M_1$ is an open subcovering of $M_R$: the restriction of $q$ to $M_1$ is a covering map onto $M$. More precisely:

- If $1+1=0$ in $R$, including when $R$ is the zero ring, then $q|_{M_1}\colon M_1\to M$ is a homeomorphism.
- If $1+1\ne 0$ in $R$, then $F_R\colon\widetilde M\to M_1$ is a homeomorphism over $M$, meaning that $q\circ F_R=p$.

## Depends on

- [Hausdorff space](../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Homeomorphism](../../topological-spaces/homeomorphism.md)
- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Local orientation of a manifold at a point](local-orientation.md)
- [The orientation cover of a manifold](orientation-cover/orientation-double-cover.md)
- [The space of local homology classes with coefficients in $R$](manifold-local-homology-covering-space.md)
- [Change of coefficients in top local homology](local-homology-change-of-coefficients.md)
- [Continuous map](../../topological-spaces/continuous-map.md)
- [Subspace topology](../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Open ball in a pseudometric space](../../metric-spaces/metric-open-ball.md)
- [Restriction of local homology](../../not-yet-classified/orientation/restrict.md)

## Proof depends on

- [The orientation cover is a two-sheeted covering space](orientation-cover/orientation-double-cover-is-covering.md)
- [The projection of local homology classes is a covering space](manifold-local-homology-covering-is-covering.md)
- [Naturality of tensoring relative integral singular chains with a coefficient group](../../not-yet-classified/tensor-coefficients/chain-iso.md)

## Expansion

Show that changing coefficients commutes with restriction from a chart ball to a point. Show that $F_R$ maps each generating open set of $\widetilde M$ homeomorphically onto an open subset of $M_R$.

## Sources

- ATLAS, [the orientation cover](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/graph/roadmap/Topology/algebraic-topology/orientation-duality/orientation-cover/orientation-double-cover.md#L3-L5) and [the space of local homology classes](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/graph/roadmap/Topology/algebraic-topology/orientation-duality/manifold-local-homology-covering-space.md#L3-L5), for the two topologies. The main result is derived here.
- Fang Sun, [*An elementary proof for Poincare Duality with local coefficients*](https://arxiv.org/abs/1709.00569v1), preprint, 2017, §§1–2.2, pp. 1–2, for the notation $M_R$ and the definition of the subset of signed classes when $2\ne 0$ in $R$.
