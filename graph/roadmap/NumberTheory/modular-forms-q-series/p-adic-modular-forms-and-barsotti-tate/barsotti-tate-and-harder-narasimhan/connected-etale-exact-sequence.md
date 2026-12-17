# Connected–étale exact sequence for finite flat group schemes

Over a complete local Noetherian ring $R$ (or Henselian local ring), every commutative finite locally free group scheme $G/R$ fits into a unique functorial short exact sequence $0 \to G^\circ \to G \to G^{\mathrm{\acute{e}t}} \to 0$ with $G^\circ$ connected and $G^{\mathrm{\acute{e}t}}$ finite étale, inducing the corresponding sequence for $p$-divisible groups.

**Theorem (Connected–étale exact sequence).** Let $R$ be a complete local Noetherian ring (more generally, any Henselian local ring) with residue field $k$.

1. (**Finite locally free group schemes**) Every commutative finite locally free group scheme $G = \operatorname{Spec} A$ over $R$ admits a unique functorial short exact sequence of commutative finite locally free group schemes over $R$:

$$
0 \longrightarrow G^\circ \longrightarrow G \longrightarrow G^{\mathrm{\acute{e}t}} \longrightarrow 0,
$$

where $G^\circ = \operatorname{Spec} A^\circ$ is **connected** (its special fiber $G^\circ_k$ is connected, equivalently $A^\circ$ is a local $R$-algebra) and $G^{\mathrm{\acute{e}t}} = \operatorname{Spec} A^{\mathrm{\acute{e}t}}$ is **étale** over $R$ (so $A^{\mathrm{\acute{e}t}}$ is the maximal finite étale $R$-subalgebra of $A$). The formation of this sequence is exact on short exact sequences of finite flat group schemes over $R$, and when $k$ is perfect and $R = k$, the sequence splits canonically.

2. (**$p$-divisible / Barsotti–Tate groups**) For any $p$-divisible group $\mathcal{G} = (G_n)_{n \ge 1}$ of height $h$ and dimension $d$ over $R$, passing to connected components and étale quotients level by level yields a canonical functorial short exact sequence of $p$-divisible groups

$$
0 \longrightarrow \mathcal{G}^\circ \longrightarrow \mathcal{G} \longrightarrow \mathcal{G}^{\mathrm{\acute{e}t}} \longrightarrow 0,
$$

where $\mathcal{G}^\circ$ is connected of dimension $d$ and height $h^\circ \ge d$, and $\mathcal{G}^{\mathrm{\acute{e}t}}$ is étale of dimension $0$ and height $h^{\mathrm{\acute{e}t}} = h - h^\circ$. Under Cartier duality, $(\mathcal{G}^\circ)^D = (\mathcal{G}^D)^{\mathrm{\acute{e}t}}$ when $\mathcal{G}^\circ$ is multiplicative (toric), and in general $\dim(\mathcal{G}) + \dim(\mathcal{G}^D) = h$.

## Depends on

- [Finite locally free group schemes and Cartier duality](../../../../AlgebraicGeometry/abelian-varieties/deformations-and-p-divisible-groups/finite-locally-free-group-schemes-and-cartier-duality.md)
- [p-divisible group](../../../../AlgebraicGeometry/abelian-varieties/deformations-and-p-divisible-groups/p-divisible-group.md)

## Proof depends on

- [Finite locally free group schemes and Cartier duality](../../../../AlgebraicGeometry/abelian-varieties/deformations-and-p-divisible-groups/finite-locally-free-group-schemes-and-cartier-duality.md)
- [p-divisible group](../../../../AlgebraicGeometry/abelian-varieties/deformations-and-p-divisible-groups/p-divisible-group.md)

## Sources

- John T. Tate, *$p$-divisible groups*, in *Proceedings of a Conference on Local Fields (Driebergen, 1966)*, Springer, 1967, §1.4, pp. 158–183, <https://doi.org/10.1007/978-3-642-87942-5_12>.
- Stephen S. Shatz, *Group schemes, formal groups, and $p$-divisible groups*, in G. Cornell and J. H. Silverman (eds.), *Arithmetic Geometry*, Springer, 1986, Chapter III, §6–§7, pp. 29–78, <https://doi.org/10.1007/978-1-4613-8655-1_3>.
