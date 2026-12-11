# Symmetry TFT (SymTFT) sandwich construction

For a unitary fusion category $\mathcal{C}$, the 2+1D Symmetry TFT (SymTFT) sandwich is the 3D slab $(\Sigma \times [0,1], Z_{\mathrm{TV}}^{\mathcal{C}}, \mathfrak{B}_{\mathrm{sym}}, \mathfrak{B}_{\mathrm{phys}})$ whose interval compactification produces a 1+1D $\mathcal{C}$-symmetric quantum theory on $\Sigma$.

Let $\mathcal{C}$ be a unitary [fusion category](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md) over $\mathbb{C}$ with [modular Drinfeld center](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md) $\mathcal{Z}(\mathcal{C})$, and let $\Sigma$ be a closed oriented $2$-manifold.

A **2+1D Symmetry TFT (SymTFT) sandwich** for a $\mathcal{C}$-symmetric 1+1D theory $\mathcal{T}$ consists of the following quadruple $(Z_{\mathrm{TV}}^{\mathcal{C}}, \mathfrak{B}_{\mathrm{sym}}, \mathfrak{B}_{\mathrm{phys}}(\mathcal{T}), \langle - | - \rangle)$ on the $3$-manifold $\Sigma \times [0, 1]$:

1. **Bulk 3D TQFT:** the [Turaev–Viro–Barrett–Westbury state sum](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-barrett-westbury-state-sum.md) and [TQFT](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-pachner-invariance.md) $Z_{\mathrm{TV}}^{\mathcal{C}} \cong Z_{\mathrm{RT}}^{\mathcal{Z}(\mathcal{C})}$ (by the [Turaev–Virelizier equivalence](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-equals-reshetikhin-turaev-of-center.md)) on $\Sigma \times [0, 1]$, whose bulk topological line operators form the modular tensor category $\mathcal{Z}(\mathcal{C})$;
2. **Topological symmetry boundary $\mathfrak{B}_{\mathrm{sym}}$ at $\Sigma \times \{0\}$:** the canonical gapped topological boundary condition determined by the regular $\mathcal{C}$-module category $\mathcal{C}$ and its [Lagrangian algebra](../module-categories-and-morita-equivalence/lagrangian-algebras-in-modular-tensor-categories.md) $L_{\mathcal{C}} \in \mathcal{Z}(\mathcal{C})$, whose boundary topological line operators form $\mathcal{C}$;
3. **Physical boundary $\mathfrak{B}_{\mathrm{phys}}(\mathcal{T})$ at $\Sigma \times \{1\}$:** a relative 1+1D field theory valued in the state space $Z_{\mathrm{TV}}^{\mathcal{C}}(\Sigma)$ (a vector $|\mathfrak{B}_{\mathrm{phys}}(\mathcal{T})\rangle \in Z_{\mathrm{TV}}^{\mathcal{C}}(\Sigma)$ for each $\Sigma$);
4. **Interval compactification pairing:** the absolute partition function on $\Sigma$ is given by the topological pairing

$$
Z_{\mathcal{T}}(\Sigma) = \langle \mathfrak{B}_{\mathrm{sym}}(\Sigma) \mid \mathfrak{B}_{\mathrm{phys}}(\mathcal{T})(\Sigma) \rangle_{Z_{\mathrm{TV}}^{\mathcal{C}}(\Sigma)},
$$

where topological defect lines of $\mathcal{C}$ on $\Sigma \times \{0\}$ generate the [$\mathcal{C}$-symmetry](fusion-category-symmetries-in-two-dimensions.md) of $\mathcal{T}$ and bulk Wilson lines $\alpha \in \mathrm{Irr}(\mathcal{Z}(\mathcal{C}))$ stretched across $[0, 1]$ organize local and $\mathcal{C}$-twisted charged operators into $\mathcal{Z}(\mathcal{C})$-multiplets.

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Lagrangian algebras in modular tensor categories](../module-categories-and-morita-equivalence/lagrangian-algebras-in-modular-tensor-categories.md)
- [Turaev–Viro–Barrett–Westbury state sum](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-barrett-westbury-state-sum.md)
- [Pachner-move invariance of the Turaev–Viro–Barrett–Westbury state sum](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-pachner-invariance.md)
- [Equivalence of Turaev–Viro and Reshetikhin–Turaev TQFTs of the Drinfeld center](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-equals-reshetikhin-turaev-of-center.md)
- [Topological defect lines and fusion-category symmetries in 1+1D](fusion-category-symmetries-in-two-dimensions.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Lagrangian algebras in modular tensor categories](../module-categories-and-morita-equivalence/lagrangian-algebras-in-modular-tensor-categories.md)
- [Turaev–Viro–Barrett–Westbury state sum](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-barrett-westbury-state-sum.md)
- [Pachner-move invariance of the Turaev–Viro–Barrett–Westbury state sum](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-pachner-invariance.md)
- [Equivalence of Turaev–Viro and Reshetikhin–Turaev TQFTs of the Drinfeld center](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-equals-reshetikhin-turaev-of-center.md)
- [Topological defect lines and fusion-category symmetries in 1+1D](fusion-category-symmetries-in-two-dimensions.md)

## Sources

- [D. Gaiotto, J. Kulp, *Orbifold groupoids*, JHEP 02 (2021), 132, Section 4](https://doi.org/10.1007/jhep02(2021)132)
- [F. Apruzzi, F. Bonetti, I. García Etxebarria, S. S. Hosseini, S. Schäfer-Nameki, *Symmetry TFTs from string theory*, Commun. Math. Phys. 402 (2023), 895–949, Section 1.1](https://doi.org/10.1007/s00220-023-04737-2)
- [J. Kaidi, K. Ohmori, Y. Zheng, *Symmetry TFTs for non-invertible defects*, Commun. Math. Phys. 404 (2023), 1021–1124, Section 1.1](https://doi.org/10.1007/s00220-023-04859-7)
- [D. S. Freed, G. W. Moore, C. Teleman, *Topological symmetry in quantum field theory*, Quantum Topol. 15 (2024), 779–869, Section 3](https://doi.org/10.4171/qt/223)
