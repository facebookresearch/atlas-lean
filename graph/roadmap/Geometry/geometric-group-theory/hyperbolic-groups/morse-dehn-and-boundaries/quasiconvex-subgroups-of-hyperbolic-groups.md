# Quasiconvex subgroups of word-hyperbolic groups

A subgroup $H$ of a word-hyperbolic group $G$ is quasiconvex in a Cayley graph $\operatorname{Cay}(G, S)$ if and only if $H$ is finitely generated and quasi-isometrically embedded in $G$; every quasiconvex subgroup is word-hyperbolic, and finite intersections of quasiconvex subgroups remain quasiconvex.

Let $G$ be a word-hyperbolic group with finite generating set $S$. A subgroup $H \le G$ is **$K$-quasiconvex** (for $K \ge 0$) in $\operatorname{Cay}(G, S)$ if every geodesic segment in $\operatorname{Cay}(G, S)$ with both endpoints in $H$ lies in the $K$-neighborhood of $H$.

**Theorem (Gromov; Short; Bridson–Haefliger).** Let $G$ be a word-hyperbolic group with finite generating set $S$, and let $H \le G$ be a subgroup.

1. $H$ is $K$-quasiconvex for some $K \ge 0$ if and only if $H$ is finitely generated and the inclusion $(H, d_T) \hookrightarrow (G, d_S)$ is a quasi-isometric embedding for some (equivalently every) finite generating set $T$ of $H$.
2. Being quasiconvex is independent of the choice of finite generating set $S$ of $G$.
3. Every quasiconvex subgroup $H \le G$ is itself word-hyperbolic.
4. If $H_1, H_2 \le G$ are quasiconvex subgroups, then $H_1 \cap H_2$ is quasiconvex (in particular finitely generated, generalizing Howson's theorem for free groups).

## Expansion

Separate into four modular results:

1. **Undistorted characterization**: if $H$ is $K$-quasiconvex, $T = H \cap B_{G, S}(2K + 1)$ generates $H$ with $|h|_T \le |h|_S$; conversely, images of $H$-geodesics under a quasi-isometric embedding $H \hookrightarrow G$ are quasi-geodesics in $\operatorname{Cay}(G, S)$ and stay within uniform distance $K$ of $G$-geodesics by the Morse lemma.
2. **Generating-set independence**: immediate from the quasi-isometric-embedding characterization in (1) and bi-Lipschitz equivalence of word metrics on $G$.
3. **Hyperbolicity of quasiconvex subgroups**: immediate from (1) and quasi-isometry-embedding inheritance of word-hyperbolicity.
4. **Intersection theorem (Short 1991)**: for $K$-quasiconvex $H_1, H_2 \le G$, every geodesic with endpoints in $H_1 \cap H_2$ lies in $N_K(H_1) \cap N_K(H_2)$, and a bounded-pigeonhole / nearest-point argument in the locally finite Cayley graph bounds $N_K(H_1) \cap N_K(H_2)$ inside a uniform neighborhood $N_{K'}(H_1 \cap H_2)$.

## Depends on

- [Word-hyperbolic groups](../is-hyperbolic.md)
- [Quasi-isometric embedding](../../../metric-geometry/coarse-geometry/quasi-isometries/is-quasi-isometric-embedding.md)
- [Cayley graph path metric and word metric equivalence](../../word-metrics-and-quasi-isometries/cayley-graphs-and-ends/cayley-graph-path-metric-and-word-metric.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)

## Proof depends on

- [Morse lemma (stability of quasi-geodesics)](morse-lemma-stability-of-quasi-geodesics.md)
- [Word-hyperbolicity is a quasi-isometry invariant](../hyperbolicity-is-a-quasi-isometry-invariant.md)
- [Cayley graph path metric and word metric equivalence](../../word-metrics-and-quasi-isometries/cayley-graphs-and-ends/cayley-graph-path-metric-and-word-metric.md)

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter III.$\Gamma$, Section 3 (Propositions III.$\Gamma$.3.5 and III.$\Gamma$.3.7).
- Hamish Short, *Quasiconvexity and a theorem of Howson's*, in *Group Theory from a Geometrical Viewpoint* (É. Ghys, A. Haefliger, and A. Verjovsky, eds.), World Scientific, 1991, 168–176, [volume DOI 10.1142/1235](https://doi.org/10.1142/1235).
