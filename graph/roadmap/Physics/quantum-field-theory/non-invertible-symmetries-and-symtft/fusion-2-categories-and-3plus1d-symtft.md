# Higher-dimensional SymTFT, Drinfeld centers of fusion 2-categories, and 3+1D categorical symmetries

Finite categorical symmetries governed by a fusion $2$-category $\mathfrak{C}$ have a braided Drinfeld center $\mathcal{Z}(\mathfrak{C})$ invariant under categorical Morita equivalence, controlling 3+1D bulk topological order, gapped boundaries via module $2$-categories, and 2-categorical symmetries in 2+1D and 3+1D QFTs.

Let $\mathfrak{C}$ be a [fusion $2$-category](fusion-2-categories-and-condensation-defects.md) over $\mathbb{C}$. Its **Drinfeld center** $\mathcal{Z}(\mathfrak{C})$ is the braided fusion $2$-category of pairs $(X, \gamma_X)$ consisting of an object $X \in \mathfrak{C}$ equipped with coherent half-braiding $1$-morphisms and invertible $2$-modifications.

**Theorem (Morita invariance of $\mathcal{Z}(\mathfrak{C})$ and higher-dimensional SymTFT correspondence).**

1. **Morita invariance of $\mathcal{Z}(\mathfrak{C})$:** If two fusion $2$-categories $\mathfrak{C}$ and $\mathfrak{D}$ over $\mathbb{C}$ are Morita equivalent (meaning $\mathfrak{D} \simeq \operatorname{End}_{\mathfrak{C}}(\mathfrak{M})^{\mathrm{mop}}$ for an indecomposable finite semisimple $\mathfrak{C}$-module $2$-category $\mathfrak{M}$), then their Drinfeld centers are equivalent as braided monoidal $2$-categories:

$$
\mathcal{Z}(\mathfrak{C}) \simeq \mathcal{Z}(\mathfrak{D}).
$$

Unlike the fusion $1$-category case, the converse fails: Morita equivalence classes of fusion $2$-categories are not completely characterized by their Drinfeld centers.
2. **3+1D bulk SymTFT for 2+1D fusion $2$-category symmetries:** In $2+1$D QFTs with finite fusion $2$-category symmetry $\mathfrak{C}$ (including finite groups, $2$-groups, and non-invertible surface/condensation defects), the bulk $3+1$D SymTFT is the extended 4D topological order governed by $\mathcal{Z}(\mathfrak{C})$ (generalizing 4D [Yetter](../state-sum-tqfts-and-higher-gauge-theory/yetter-4d-higher-gauge-tqft.md) and [Crane–Yetter](../state-sum-tqfts-and-higher-gauge-theory/crane-yetter-4d-state-sum.md) models), whose gapped topological boundaries correspond to finite semisimple $\mathfrak{C}$-module $2$-categories.
3. **3+1D QFTs and fusion $2$-/$3$-category symmetries:** In $3+1$D QFTs, finite $1$-form, $2$-group, and non-invertible surface-and-line symmetries (such as $2\mathrm{Rep}(G)$ and $2\mathrm{Vec}_G$-based symmetries obtained by gauging finite groups or $2$-groups) organize into fusion $2$-categories of codimension-$\ge 2$ defects and fusion $3$-categories of all topological defects, whose anomalies and gapped phases are encoded by the $4+1$D SymTFT sandwich.

## Expansion

A full breakdown of this frontier umbrella requires expanding the following missing sub-results:

- **Finite semisimple $2$-categories and condensation monads:** Karoubi/condensation completion of $\mathbb{C}$-linear $2$-categories, Gaiotto–Johnson-Freyd splitting of condensation monads, and connected-component decomposition.
- **Braided, sylleptic, and non-degenerate fusion $2$-categories:** strictification, syllepses, Müger $2$-center $\mathcal{Z}_2(\mathfrak{B})$, and non-degeneracy $\mathcal{Z}_2(\mathfrak{B}) \simeq 2\mathrm{Vec}_{\mathbb{C}}$.
- **Drinfeld center $\mathcal{Z}(\mathfrak{C})$ and finite semisimple module $2$-categories:** construction of $\mathcal{Z}(\mathfrak{C})$, separable algebras in fusion $2$-categories, Décoppet's Morita equivalence theorem, and classification of module $2$-categories over $2\mathrm{Vec}_G^\pi$.
- **Extended 4D and 5D state-sum TQFTs:** Douglas–Reutter 4D state-sum TQFT from a spherical fusion $2$-category, fully extended cobordism-hypothesis formulation of the $3+1$D and $4+1$D SymTFT sandwiches, and fusion $3$-category extensions for full codimension-$1$ symmetries in $3+1$D.

## Depends on

- [Fusion 2-categories and condensation defects](fusion-2-categories-and-condensation-defects.md)
- [Higher-form and 2-group global symmetries](higher-form-and-2-group-symmetries.md)
- [Symmetry TFT (SymTFT) sandwich construction](symmetry-tft-sandwich-construction.md)
- [Categorical Morita equivalence and Drinfeld-center invariance](../module-categories-and-morita-equivalence/categorical-morita-equivalence-and-center-invariance.md)
- [Yetter's 4D higher-gauge state-sum TQFT](../state-sum-tqfts-and-higher-gauge-theory/yetter-4d-higher-gauge-tqft.md)
- [Crane–Yetter–Kauffman 4D state-sum TQFT](../state-sum-tqfts-and-higher-gauge-theory/crane-yetter-4d-state-sum.md)

## Proof depends on

- [Fusion 2-categories and condensation defects](fusion-2-categories-and-condensation-defects.md)
- [Higher-form and 2-group global symmetries](higher-form-and-2-group-symmetries.md)
- [Symmetry TFT (SymTFT) sandwich construction](symmetry-tft-sandwich-construction.md)
- [Gapped boundary conditions of the SymTFT via Lagrangian algebras](symtft-gapped-boundaries-and-lagrangian-algebras.md)
- [Categorical Morita equivalence and Drinfeld-center invariance](../module-categories-and-morita-equivalence/categorical-morita-equivalence-and-center-invariance.md)
- [Yetter's 4D higher-gauge state-sum TQFT](../state-sum-tqfts-and-higher-gauge-theory/yetter-4d-higher-gauge-tqft.md)
- [Crane–Yetter–Kauffman 4D state-sum TQFT](../state-sum-tqfts-and-higher-gauge-theory/crane-yetter-4d-state-sum.md)

## Sources

- [T. D. Décoppet, *Drinfeld centers and Morita equivalence classes of fusion 2-categories*, Compositio Math. 161 (2025), 305–340, Theorem 2.3.2 and the discussion following it](https://doi.org/10.1112/s0010437x24007553)
- [T. D. Décoppet, *Finite semisimple module 2-categories*, Selecta Math. 31 (2025), Section 3](https://doi.org/10.1007/s00029-024-00998-4)
- [T. Johnson-Freyd, *On the classification of topological orders*, Commun. Math. Phys. 393 (2022), 989–1033, Theorems 1 and 2](https://doi.org/10.1007/s00220-022-04380-3)
- [L. Kong, T. Lan, X.-G. Wen, Z.-H. Zhang, H. Zheng, *Algebraic higher symmetry and categorical symmetry: A holographic and entanglement view of symmetry*, Phys. Rev. Research 2 (2020), 043086](https://doi.org/10.1103/physrevresearch.2.043086)
- [L. Bhardwaj, L. E. Bottini, S. Schäfer-Nameki, A. Tiwari, *Non-invertible higher-categorical symmetries*, SciPost Phys. 14 (2023), 007](https://doi.org/10.21468/SciPostPhys.14.1.007)
- [D. S. Freed, G. W. Moore, C. Teleman, *Topological symmetry in quantum field theory*, Quantum Topol. 15 (2024), 779–869, Sections 2 and 4](https://doi.org/10.4171/qt/223)
