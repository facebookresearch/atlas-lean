# Pointed fusion category Vec_G^omega from a 3-cocycle

For a finite group $G$ and a normalized $3$-cocycle $\omega \in Z^3(G, \mathbb{C}^\times)$, the category $\mathrm{Vec}_G^\omega$ of finite-dimensional $G$-graded complex vector spaces with associator twisted by $\omega$ is a pointed fusion category whose equivalence class depends only on $[\omega] \in H^3(G, \mathbb{C}^\times)$.

Let $G$ be a finite group ($|G| \ge 1$) and let $\omega : G^3 \to \mathbb{C}^\times$ be a normalized $3$-cocycle ($\omega(g, h, k) = 1$ whenever $g = 1$, $h = 1$, or $k = 1$), satisfying the $3$-cocycle identity for all $g_1, g_2, g_3, g_4 \in G$:

$$
\omega(g_1, g_2, g_3) \, \omega(g_1, g_2 g_3, g_4) \, \omega(g_2, g_3, g_4) = \omega(g_1 g_2, g_3, g_4) \, \omega(g_1, g_2, g_3 g_4).
$$

The **twisted $G$-graded vector space category** $\mathrm{Vec}_G^\omega$ is the abelian $\mathbb{C}$-linear semisimple category of finite-dimensional $G$-graded complex vector spaces $V = \bigoplus_{g \in G} V_g$, with simple objects $\mathbb{C}_g$ ($g \in G$), convolution tensor product $(V \otimes W)_x = \bigoplus_{gh = x} V_g \otimes_{\mathbb{C}} W_h$, unit $\mathbf{1} = \mathbb{C}_1$, and associativity isomorphism

$$
\alpha_{U,V,W} : (U_g \otimes V_h) \otimes W_k \xrightarrow{\sim} U_g \otimes (V_h \otimes W_k), \qquad (u \otimes v) \otimes w \longmapsto \omega(g, h, k) \, u \otimes (v \otimes w).
$$

The $3$-cocycle identity for $\omega$ is precisely the [pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md) for the skeletal $F$-symbols $F^{g,h,k}_{ghk} = \omega(g,h,k)$. Every simple object $\mathbb{C}_g$ is invertible with dual $\mathbb{C}_{g^{-1}}$ and [Frobenius–Perron dimension](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md) $1$, so $\mathrm{Vec}_G^\omega$ is a pointed [fusion category](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md) of [rank](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/rank-of-a-fusion-category.md) $|G|$ and $\operatorname{FPdim}(\mathrm{Vec}_G^\omega) = |G|$. Two cocycles $\omega, \omega' \in Z^3(G, \mathbb{C}^\times)$ yield monoidally equivalent categories via an identity-on-objects functor if and only if $[\omega] = [\omega']$ in $H^3(G, \mathbb{C}^\times)$, and every pointed fusion category over $\mathbb{C}$ is monoidally equivalent to $\mathrm{Vec}_G^\omega$ for some finite group $G$ and $[\omega] \in H^3(G, \mathbb{C}^\times)$.

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Rank of a fusion category](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/rank-of-a-fusion-category.md)
- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Frobenius–Perron dimension of a fusion category](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Rank of a fusion category](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/rank-of-a-fusion-category.md)
- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Frobenius–Perron dimension of a fusion category](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md)

## Sources

- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Examples 2.3.8 and 4.10.4](https://doi.org/10.1090/surv/205)
