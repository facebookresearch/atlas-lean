# Discrete 2-group higher gauge configurations and fake flatness

A discrete higher gauge configuration for a crossed module $(H \xrightarrow{t} G, \triangleright)$ on a triangulated manifold assigns $G$-holonomies to edges and $H$-holonomies to faces satisfying fake flatness on $2$-simplices and $2$-flatness on $3$-simplices.

Let $\mathcal{G} = (G, H, t, \triangleright)$ be a [crossed module](crossed-modules-and-strict-2-groups.md) and let $(M, \mathcal{T})$ be a finite triangulated $n$-manifold ($n \ge 3$) equipped with a branching structure (acyclic edge orientation giving a total ordering $v_0 < v_1 < \dots < v_k$ on each $k$-simplex). Extending discrete principal $G$-connections (cf. continuum [principal bundles and Ehresmann connections](../../relativity-and-mathematical-physics/principal-bundles-and-yang-mills/principal-bundle-and-ehresmann-connection.md)), a **discrete flat $\mathcal{G}$-configuration** (or **simplicial $2$-cocycle** with values in $\mathcal{G}$) consists of:

1. edge $1$-holonomies $g_{ij} \in G$ for every directed edge $(v_i < v_j) \in E(\mathcal{T})$;
2. face $2$-holonomies $h_{ijk} \in H$ for every oriented $2$-simplex $(v_i < v_j < v_k) \in F(\mathcal{T})$,

subject to two algebraic curvature conditions:

- **Fake flatness** on every $2$-simplex $(v_0 < v_1 < v_2)$:

$$
t(h_{012}) \, g_{01} \, g_{12} = g_{02},
$$

ensuring that the $1$-form curvature around the boundary of a triangle lies in $\operatorname{im}(t)$ and equals the target of the surface $2$-holonomy $h_{012}$;
- **$2$-flatness** ($2$-curvature vanishing) on every $3$-simplex $(v_0 < v_1 < v_2 < v_3)$:

$$
h_{013} \, (g_{01} \triangleright h_{123}) = h_{023} \, h_{012},
$$

whose image under $t$ is automatically consistent with fake flatness by equivariance $t(g_{01} \triangleright h_{123}) = g_{01} t(h_{123}) g_{01}^{-1}$.

Two configurations are gauge equivalent under **vertex $1$-gauge transformations** $\gamma_v \in G$ and **edge $2$-gauge transformations** $\lambda_{ij} \in H$ acting (with $\hat{g}_{ij} = \gamma_i g_{ij} \gamma_j^{-1}$) by

$$
g'_{ij} = t(\lambda_{ij}) \hat{g}_{ij}, \qquad h'_{ijk} = \lambda_{ik} (\gamma_i \triangleright h_{ijk}) (\hat{g}_{ij} \triangleright \lambda_{jk}^{-1}) \lambda_{ij}^{-1},
$$

which preserve both fake flatness and $2$-flatness for general (possibly non-abelian) crossed modules. Let $\mathrm{Flat}(\mathcal{T}, \mathcal{G})$ denote the set of discrete flat $\mathcal{G}$-configurations on $\mathcal{T}$.

## Depends on

- [Crossed modules and equivalence with strict 2-groups](crossed-modules-and-strict-2-groups.md)

## Proof depends on

- [Crossed modules and equivalence with strict 2-groups](crossed-modules-and-strict-2-groups.md)

## Informally uses

- [Principal bundles and Ehresmann connections](../../relativity-and-mathematical-physics/principal-bundles-and-yang-mills/principal-bundle-and-ehresmann-connection.md)

## Sources

- [H. Pfeiffer, *Higher gauge theory and a non-Abelian generalization of 2-form electrodynamics*, Ann. Physics 308 (2003), 447–477, Sections 4.2 and 4.3](https://doi.org/10.1016/s0003-4916(03)00147-7)
- [J. F. Martins, T. Porter, *On Yetter's invariant and an extension of the Dijkgraaf–Witten invariant to categorical groups*, Theory Appl. Categ. 18 (2007), 118–150, Section 1.2.1](https://doi.org/10.70930/tac/lrpb1xih)
