# Bass–Serre subgroup theorem unifying Nielsen–Schreier and Kurosh

Restricting the action of $G = \pi_1(\mathcal{G}, Y, T)$ on its Bass–Serre tree $\widetilde{X}$ to any subgroup $H \le G$ realizes $H$ as the fundamental group of a graph of groups whose vertex and edge groups are intersections $H \cap g G_v g^{-1}$ and $H \cap g \alpha_{\bar{e}}(G_e) g^{-1}$, yielding the Nielsen–Schreier and Kurosh subgroup theorems as immediate corollaries.

**Theorem (Bass–Serre Subgroup Theorem — Serre, Ch. I, §§3.3, 5.4–5.5).** Let $G = \pi_1(\mathcal{G}, Y, T)$ be the fundamental group of a graph of groups acting without inversions on its Bass–Serre tree $\widetilde{X}$, and let $H \le G$ be any subgroup.

1. (**General subgroup splitting — Theorem 13 applied to $H \curvearrowright \widetilde{X}$.**) Restricting the action of $G$ to $H$ yields an inversion-free action $H \curvearrowright \widetilde{X}$. By the Fundamental Theorem of Bass–Serre Theory, $H$ is isomorphic to the fundamental group of a quotient graph of groups $(\mathcal{H}, H \backslash \widetilde{X})$ whose vertex groups are indexed by double cosets $H g G_v \in H \backslash G / G_v$ with stabilizers $H \cap g G_v g^{-1}$, and whose edge groups are indexed by double cosets $H g \alpha_{\bar{e}}(G_e)$ with stabilizers $H \cap g \alpha_{\bar{e}}(G_e) g^{-1}$.
2. (**Kurosh subgroup theorem via trees — Serre, §5.5, Theorem 14.**) If $G = *_{i \in I} A_i$ is a free product (represented by a **tree** of groups $Y$ with trivial edge groups and vertex groups $A_i$), then every edge stabilizer of $H \curvearrowright \widetilde{X}$ is trivial, so collapsing a spanning tree of $H \backslash \widetilde{X}$ yields a free-product decomposition

    $$
    H \cong F \; * \; \operatorname*{*}_{i \in I} \; \operatorname*{*}_{g \in H \backslash G / A_i} \bigl(H \cap g A_i g^{-1}\bigr),
    $$

    where $F \cong \pi_1(H \backslash \widetilde{X})$ is a free group.
3. (**Nielsen–Schreier theorem via trees — Serre, §§3.3–3.4.**) If $G$ is a free group, then $G$ acts freely on a tree $\widetilde{X}$ (for example its Cayley tree when $Y$ is a bouquet of loops with trivial vertex and edge groups); hence every subgroup $H \le G$ acts freely on $\widetilde{X}$ and is therefore free, with rank formula $\operatorname{rank}(H) - 1 = [G : H](\operatorname{rank}(G) - 1)$ when $G$ is finitely generated and $[G : H] < \infty$ (counting Euler characteristics of the finite covering graph $H \backslash \widetilde{X} \to G \backslash \widetilde{X}$).

## Background

- [Nielsen–Schreier theorem](../../../GroupTheory/free-groups/free-groups-and-actions-on-trees/nielsen-schreier-theorem.md): the free-group case recovered in item (3).
- [Kurosh subgroup theorem](../../../GroupTheory/free-groups/free-products/kurosh-subgroup-theorem.md): the free-product case recovered in item (2).

## Depends on

- [Fundamental theorem of Bass–Serre theory](fundamental-theorem-of-bass-serre-theory.md)
- [Subgroup](../../../GroupTheory/group-basics/subgroup.md)

## Proof depends on

- [Fundamental theorem of Bass–Serre theory](fundamental-theorem-of-bass-serre-theory.md)
- [A group is free if and only if it acts freely on a tree](../../../GroupTheory/free-groups/free-groups-and-actions-on-trees/free-groups-are-the-groups-acting-freely-on-trees.md)

## Sources

- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7), Chapter I, Sections 3.3–3.4, Section 5.4 (Theorem 13), and Section 5.5 (Theorem 14).
