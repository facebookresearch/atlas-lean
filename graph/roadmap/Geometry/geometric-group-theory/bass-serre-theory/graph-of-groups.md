# Graph of groups

A graph of groups $(\mathcal{G}, Y)$ consists of a connected Serre graph $Y$, a vertex group $G_v$ for each $v \in V(Y)$, an edge group $G_e = G_{\bar{e}}$ for each oriented edge $e \in E(Y)$, and injective monomorphisms $\alpha_e : G_e \hookrightarrow G_{t(e)}$ identifying each edge group with a subgroup of its terminal vertex group.

**Definition (Graph of groups — Serre, Ch. I, §4.4 and §5.1).** Let $Y = (V, E, o, t, \bar{\cdot})$ be a nonempty connected Serre graph. A **graph of groups** $(\mathcal{G}, Y)$ over $Y$ consists of:

1. A group $G_v$ for every vertex $v \in V(Y)$;
2. A group $G_e$ for every oriented edge $e \in E(Y)$ such that $G_{\bar{e}} = G_e$; and
3. An injective group homomorphism $\alpha_e : G_e \hookrightarrow G_{t(e)}$ for every oriented edge $e \in E(Y)$ (hence $\alpha_{\bar{e}} : G_e \hookrightarrow G_{o(e)}$ embeds $G_e$ into the origin vertex group as well).

Special cases recover the classical group-theoretic constructions: when $Y$ is a single geometric edge (segment) with vertices $u, v$ and edge $e$ ($o(e) = u, t(e) = v$), $(\mathcal{G}, Y)$ encodes an amalgam datum $G_u \hookleftarrow G_e \hookrightarrow G_v$; when $Y$ is a single loop at one vertex $v$ with edge $e$, $(\mathcal{G}, Y)$ encodes an HNN datum with two embeddings $\alpha_{\bar{e}}, \alpha_e : G_e \hookrightarrow G_v$.

## Depends on

- [Serre graphs and inversion-free group actions on trees](serre-graph-and-inversion-free-action.md)
- [Subgroup](../../../GroupTheory/group-basics/subgroup.md)

## Proof depends on

None.

## Sources

- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7), Chapter I, Sections 4.4 and 5.1.
