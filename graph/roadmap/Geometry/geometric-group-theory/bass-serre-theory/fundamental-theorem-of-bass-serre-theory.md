# Fundamental theorem of Bass–Serre theory

Every group $G$ acting without inversions on a tree $X$ is isomorphic to the fundamental group $\pi_1(\mathcal{G}, Y, T_0)$ of a quotient graph of groups $(\mathcal{G}, Y)$ over $Y = G \backslash X$ built from vertex and edge stabilizers, and $X$ is $G$-equivariantly isomorphic to the Bass–Serre universal covering tree $\widetilde{X}(\mathcal{G}, Y, T_0)$.

**Theorem (Fundamental Theorem of Bass–Serre Theory — Serre, Ch. I, §5.4, Theorem 13).** Let a group $G$ act without inversions on a tree $X$, let $Y = G \backslash X$ be the quotient Serre graph with projection $p : X \to Y$, fix a spanning tree $T_0 \subseteq Y$, and fix an orientation $E^+ \subseteq E(Y)$.

1. (**Quotient graph of groups.**) Choose a section (lift) $j : T_0 \hookrightarrow X$ of $p$ over the spanning tree $T_0$ (which exists by Serre, Proposition I.14). Extend $j$ to every **positive** oriented edge $e \in E^+ \setminus E(T_0)$ by choosing an edge $j(e) \in E(X)$ projecting to $e$ with $o(j(e)) = j(o(e))$, and set $j(\bar{e}) = \overline{j(e)}$ for every $e \in E^+$ (note $j(e)$ for $e \in E(T_0)$ is already determined). For each $e \in E^+$, choose an element $\gamma_e \in G$ such that $\gamma_e \cdot j(t(e)) = t(j(e))$ (taking $\gamma_e = 1$ for $e \in E^+ \cap E(T_0)$), and set $\gamma_{\bar{e}} = \gamma_e^{-1}$. Define the quotient graph of groups $(\mathcal{G}, Y)$ by

    $$
    G_v = \operatorname{Stab}_G\bigl(j(v)\bigr) \;\; (v \in V(Y)),
    \qquad
    G_e = G_{\bar{e}} = \operatorname{Stab}_G\bigl(j(e)\bigr) \;\; (e \in E^+),
    $$

    with edge monomorphisms specified for each $e \in E^+$ by

    $$
    \alpha_{\bar{e}}(a) = a \in G_{o(e)},
    \qquad
    \alpha_e(a) = \gamma_e^{-1} a \gamma_e \in G_{t(e)} \qquad (a \in G_e).
    $$

2. (**Equivariant isomorphism.**) The maps $G_v \hookrightarrow G$ and $g_e \mapsto \gamma_e$ ($e \in E(Y)$) induce a group isomorphism

    $$
    \Phi : \pi_1(\mathcal{G}, Y, T_0) \xrightarrow{\;\sim\;} G
    $$

    together with a $\Phi$-equivariant isomorphism of trees $\Psi : \widetilde{X}(\mathcal{G}, Y, T_0) \xrightarrow{\sim} X$ sending $(g G_v, v) \mapsto \Phi(g) \cdot j(v)$ and $(g \alpha_{\bar{e}}(G_e), e) \mapsto \Phi(g) \cdot j(e)$ for $e \in E^+$.

**Proof outline.** For $e \in E^+$ and $a \in G_e = \operatorname{Stab}_G(j(e))$, $a$ fixes $t(j(e)) = \gamma_e \cdot j(t(e))$, so $\gamma_e^{-1} a \gamma_e$ fixes $j(t(e))$ and lies in $G_{t(e)}$, making $\alpha_e$ well-defined and satisfying $\gamma_e \alpha_e(a) \gamma_e^{-1} = \alpha_{\bar{e}}(a)$. Hence $\Phi$ is a well-defined homomorphism and $\Psi$ is a $\Phi$-equivariant graph morphism between trees (using Theorem I.12 for $\widetilde{X}$). For every vertex $v \in V(Y)$, $\Psi$ induces a bijection on the stars of edges incident to $j(v)$ (via the orbit-stabilizer correspondence between cosets $G_v / \alpha_{\bar{e}}(G_e)$ and edges projecting to $e$ with origin $j(v)$). A locally bijective morphism from a connected graph to a tree is a covering map, hence an isomorphism of trees because $X$ is simply connected; equivariance and matching vertex stabilizers then force $\Phi$ to be a group isomorphism.

## Background

- [Structure theorem of Bass–Serre theory](../../../GroupTheory/free-groups/free-groups-and-actions-on-trees/bass-serre-structure-theorem.md): companion summary page in the free-groups module; this page provides the full constructive quotient graph of groups and universal covering isomorphism.

## Depends on

- [Graph of groups](graph-of-groups.md)
- [Fundamental group of a graph of groups](fundamental-group-of-graph-of-groups.md)
- [Bass–Serre universal covering graph of a graph of groups](bass-serre-covering-tree.md)
- [The Bass–Serre universal covering graph is a tree](bass-serre-covering-graph-is-a-tree.md)

## Proof depends on

- [The Bass–Serre universal covering graph is a tree](bass-serre-covering-graph-is-a-tree.md)
- [Higgins–Serre normal form theorem for graphs of groups](normal-form-graph-of-groups.md)

## Sources

- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7), Chapter I, Section 3.1 (Proposition 14) and Section 5.4 (Theorem 13).
