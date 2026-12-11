# Gapped boundary conditions of the SymTFT via Lagrangian algebras

Topological (gapped) boundary conditions of the 2+1D SymTFT $Z_{\mathrm{RT}}^{\mathcal{Z}(\mathcal{C})}$ are classified by Lagrangian algebras $L \in \mathcal{Z}(\mathcal{C})$, with boundary symmetry $\mathcal{Z}(\mathcal{C})_L \simeq \mathcal{C}^*_{\mathcal{M}}$ and boundary change implementing generalized gauging.

Let $\mathcal{C}$ be a unitary fusion category over $\mathbb{C}$ with [modular Drinfeld center](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md) $\mathcal{Z}(\mathcal{C})$, and consider the 2+1D [SymTFT sandwich](symmetry-tft-sandwich-construction.md) $Z_{\mathrm{TV}}^{\mathcal{C}} \cong Z_{\mathrm{RT}}^{\mathcal{Z}(\mathcal{C})}$.

**Theorem (SymTFT gapped boundary classification and gauging by boundary change).**

1. **Classification by Lagrangian algebras:** Simple topological (gapped) boundary conditions $\mathfrak{B}_L$ of the 2+1D SymTFT $Z_{\mathrm{RT}}^{\mathcal{Z}(\mathcal{C})}$ are in bijection with isomorphism classes of [Lagrangian algebras](../module-categories-and-morita-equivalence/lagrangian-algebras-in-modular-tensor-categories.md) $L = \bigoplus_{a \in \mathrm{Irr}(\mathcal{Z}(\mathcal{C}))} X_a^{\oplus n_a(L)}$ in $\mathcal{Z}(\mathcal{C})$, equivalently with equivalence classes of indecomposable unitary finite semisimple left [$\mathcal{C}$-module categories](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md) $\mathcal{M}$ via $L = L_{\mathcal{M}}$ (matching the microscopic [string-net gapped boundaries](../lattice-models-of-topological-order/gapped-boundaries-of-string-net-models.md)).
2. **Condensation and boundary symmetry category:** A bulk anyon line $a \in \mathrm{Irr}(\mathcal{Z}(\mathcal{C}))$ can terminate topologically on $\mathfrak{B}_L$ with junction multiplicity $n_a(L) = \dim_{\mathbb{C}} \operatorname{Hom}_{\mathcal{Z}(\mathcal{C})}(X_a, L)$, and the fusion category of topological defect lines supported on $\mathfrak{B}_L$ is the category of right $L$-modules in $\mathcal{Z}(\mathcal{C})$, which is monoidally equivalent to the [dual fusion category](../module-categories-and-morita-equivalence/dual-fusion-category.md):

$$
\mathcal{Z}(\mathcal{C})_{L_{\mathcal{M}}} \simeq \mathcal{C}^*_{\mathcal{M}}.
$$

3. **Generalized gauging as change of symmetry boundary:** Holding the physical boundary $\mathfrak{B}_{\mathrm{phys}}(\mathcal{T})$ fixed and replacing the symmetry boundary $\mathfrak{B}_{\mathrm{sym}}$ from $L_{\mathcal{C}}$ to another Lagrangian algebra $L_{\mathcal{M}}$ produces the [gauged theory](dual-symmetry-category-under-gauging.md) $\mathcal{T}/A$ (where $\mathcal{M} \simeq \mathrm{Mod}_{\mathcal{C}}(A)$) equipped with its dual symmetry category $\mathcal{C}^*_{\mathcal{M}}$.

## Depends on

- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Semisimple module category over a fusion category](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md)
- [Turaev–Viro–Barrett–Westbury state sum](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-barrett-westbury-state-sum.md)
- [Equivalence of Turaev–Viro and Reshetikhin–Turaev TQFTs of the Drinfeld center](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-equals-reshetikhin-turaev-of-center.md)
- [Symmetry TFT (SymTFT) sandwich construction](symmetry-tft-sandwich-construction.md)
- [Lagrangian algebras in modular tensor categories](../module-categories-and-morita-equivalence/lagrangian-algebras-in-modular-tensor-categories.md)
- [Dual fusion category of a module category](../module-categories-and-morita-equivalence/dual-fusion-category.md)
- [Dual symmetry category under generalized gauging](dual-symmetry-category-under-gauging.md)
- [Gapped boundaries of Kitaev and Levin–Wen models via module categories](../lattice-models-of-topological-order/gapped-boundaries-of-string-net-models.md)

## Proof depends on

- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Semisimple module category over a fusion category](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md)
- [Turaev–Viro–Barrett–Westbury state sum](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-barrett-westbury-state-sum.md)
- [Equivalence of Turaev–Viro and Reshetikhin–Turaev TQFTs of the Drinfeld center](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-equals-reshetikhin-turaev-of-center.md)
- [Symmetry TFT (SymTFT) sandwich construction](symmetry-tft-sandwich-construction.md)
- [Lagrangian algebras in modular tensor categories](../module-categories-and-morita-equivalence/lagrangian-algebras-in-modular-tensor-categories.md)
- [Dual fusion category of a module category](../module-categories-and-morita-equivalence/dual-fusion-category.md)
- [Dual symmetry category under generalized gauging](dual-symmetry-category-under-gauging.md)
- [Gapped boundaries of Kitaev and Levin–Wen models via module categories](../lattice-models-of-topological-order/gapped-boundaries-of-string-net-models.md)

## Sources

- [A. Kapustin, N. Saulina, *Topological boundary conditions in abelian Chern–Simons theory*, Nucl. Phys. B 845 (2011), 393–435, Section 3](https://doi.org/10.1016/j.nuclphysb.2010.12.017)
- [J. Fuchs, C. Schweigert, A. Valentino, *Bicategories for boundary conditions and for surface defects in 3-d TFT*, Commun. Math. Phys. 321 (2013), 543–575, Section 3](https://doi.org/10.1007/s00220-013-1723-0)
- [L. Kong, *Anyon condensation and tensor categories*, Nucl. Phys. B 886 (2014), 436–482, Section 5.1](https://doi.org/10.1016/j.nuclphysb.2014.07.003)
- [J. Kaidi, K. Ohmori, Y. Zheng, *Symmetry TFTs for non-invertible defects*, Commun. Math. Phys. 404 (2023), 1021–1124, Section 1.1](https://doi.org/10.1007/s00220-023-04859-7)
