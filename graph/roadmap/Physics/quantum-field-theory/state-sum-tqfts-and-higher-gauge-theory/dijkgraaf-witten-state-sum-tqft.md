# Three-dimensional Dijkgraaf–Witten state-sum model

For a finite group $G$ and a normalized $3$-cocycle $\omega \in Z^3(G, U(1))$, the Dijkgraaf–Witten state sum evaluates a closed oriented triangulated $3$-manifold by summing the product of $\omega$-weights over all flat $G$-colorings of the edges.

Let $G$ be a finite group ($|G| \ge 1$) and let $\omega : G^3 \to U(1) \subset \mathbb{C}^\times$ be a normalized $3$-cocycle as in [$\mathrm{Vec}_G^\omega$](../module-categories-and-morita-equivalence/pointed-fusion-category-vec-g-omega.md). Let $(M, \mathcal{T})$ be a closed oriented combinatorial $3$-manifold equipped with a **branching structure** (an orientation of each edge $e \in E(\mathcal{T})$ that is acyclic on every simplex, giving a total order $v_0 < v_1 < v_2 < v_3$ on the vertices of each $3$-simplex $\Delta \in T_3(\mathcal{T})$).

A **flat $G$-coloring** (discrete $G$-connection) on $\mathcal{T}$ is an assignment $\phi : E(\mathcal{T}) \to G$ to directed edges satisfying the flatness condition $\phi(v_0 v_2) = \phi(v_0 v_1)\phi(v_1 v_2)$ on every $2$-simplex $(v_0 < v_1 < v_2)$ of $\mathcal{T}$. Let $\mathrm{Flat}(\mathcal{T}, G)$ denote the finite set of flat $G$-colorings. For each $3$-simplex $\Delta = (v_0 < v_1 < v_2 < v_3)$, let $\varepsilon(\Delta) = +1$ if the vertex ordering induces the orientation of $M$ and $\varepsilon(\Delta) = -1$ otherwise.

The **Dijkgraaf–Witten state sum** of $(M, \mathcal{T})$ is

$$
Z_{\mathrm{DW}}^{G,\omega}(M, \mathcal{T}) = \frac{1}{|G|^{|V(\mathcal{T})|}} \sum_{\phi \in \mathrm{Flat}(\mathcal{T}, G)} \prod_{\Delta = (v_0 < v_1 < v_2 < v_3) \in T_3(\mathcal{T})} \omega\bigl(\phi(v_0 v_1), \phi(v_1 v_2), \phi(v_2 v_3)\bigr)^{\varepsilon(\Delta)},
$$

where $|G|^{|V(\mathcal{T})|} \ge 1$ is strictly positive. When $\omega = 1$ (untwisted Dijkgraaf–Witten theory) and $M$ is connected, the formula reduces to $Z_{\mathrm{DW}}^{G,1}(M) = |\operatorname{Hom}(\pi_1(M), G)| / |G|$.

## Depends on

- [Pointed fusion category Vec_G^omega from a 3-cocycle](../module-categories-and-morita-equivalence/pointed-fusion-category-vec-g-omega.md)

## Proof depends on

- [Pointed fusion category Vec_G^omega from a 3-cocycle](../module-categories-and-morita-equivalence/pointed-fusion-category-vec-g-omega.md)

## Sources

- [R. Dijkgraaf, E. Witten, *Topological gauge theories and group cohomology*, Commun. Math. Phys. 129 (1990), 393–429, Section 6](https://doi.org/10.1007/bf02096988)
- [D. S. Freed, F. Quinn, *Chern–Simons theory with finite gauge group*, Commun. Math. Phys. 156 (1993), 435–472, Section 1](https://doi.org/10.1007/bf02096860)
