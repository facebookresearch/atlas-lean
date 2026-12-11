# Classification of 1+1D symmetric gapped phases via SymTFT and module categories

Indecomposable 1+1D gapped phases with unitary fusion-category symmetry $\mathcal{C}$ are classified by indecomposable $\mathcal{C}$-module categories $\mathcal{N}$, equivalently by gapped physical boundaries $L_{\mathcal{N}}$ of the 2+1D SymTFT $Z_{\mathrm{RT}}^{\mathcal{Z}(\mathcal{C})}$, with ground-state degeneracy equal to $\mathrm{rank}(\mathcal{N}) = \langle L_{\mathcal{C}}, L_{\mathcal{N}} \rangle$.

Let $\mathcal{C}$ be a unitary fusion category over $\mathbb{C}$ with [modular Drinfeld center](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md) $\mathcal{Z}(\mathcal{C})$ and canonical symmetry boundary $\mathfrak{B}_{\mathrm{sym}} = \mathfrak{B}_{L_{\mathcal{C}}}$ in the [SymTFT sandwich](symmetry-tft-sandwich-construction.md). A **1+1D $\mathcal{C}$-symmetric gapped phase** (in the infrared) is modeled by a unitary $\mathcal{C}$-equivariant 2D [Atiyah–Segal TQFT](../state-sum-tqfts-and-higher-gauge-theory/atiyah-segal-tqft-axioms.md), equivalently by taking the physical boundary $\mathfrak{B}_{\mathrm{phys}}$ of the SymTFT sandwich to be a [gapped boundary](symtft-gapped-boundaries-and-lagrangian-algebras.md) $\mathfrak{B}_{L_{\mathcal{N}}}$.

**Theorem (Categorical Landau classification of 1+1D gapped phases).**

1. **Classification by module categories:** Equivalence classes of indecomposable 1+1D $\mathcal{C}$-symmetric gapped phases are in bijection with equivalence classes of indecomposable unitary finite semisimple left [$\mathcal{C}$-module categories](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md) $\mathcal{N}$ (equivalently, [Lagrangian algebras](../module-categories-and-morita-equivalence/lagrangian-algebras-in-modular-tensor-categories.md) $L_{\mathcal{N}} \in \mathcal{Z}(\mathcal{C})$).
2. **Ground-state degeneracy formula:** Upon interval compactification of the sandwich $(\mathfrak{B}_{L_{\mathcal{C}}}, \mathfrak{B}_{L_{\mathcal{N}}})$, the vacuum Hilbert space on $S^1$ has dimension equal to the number of simple objects of $\mathcal{N}$, given identically by the inner product of the two Lagrangian algebra multiplicity vectors in $\mathcal{Z}(\mathcal{C})$:

$$
\dim_{\mathbb{C}} \mathcal{H}_{\mathrm{gs}}(S^1) = |\mathrm{Irr}(\mathcal{N})| = \sum_{a \in \mathrm{Irr}(\mathcal{Z}(\mathcal{C}))} n_a(L_{\mathcal{C}}) \, n_a(L_{\mathcal{N}}).
$$

3. **Order parameters and symmetry breaking:** The local order parameters distinguishing the $|\mathrm{Irr}(\mathcal{N})|$ vacua are precisely the bulk anyon lines $a \in \mathrm{Irr}(\mathcal{Z}(\mathcal{C}))$ that simultaneously condense on both $\mathfrak{B}_{L_{\mathcal{C}}}$ and $\mathfrak{B}_{L_{\mathcal{N}}}$ ($n_a(L_{\mathcal{C}}) n_a(L_{\mathcal{N}}) > 0$); a unique symmetric ground state occurs if and only if $\mathrm{rank}(\mathcal{N}) = 1$ (a [fiber functor](anomalies-and-fiber-functor-obstruction.md)).

## Depends on

- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Atiyah–Segal axioms for topological quantum field theories](../state-sum-tqfts-and-higher-gauge-theory/atiyah-segal-tqft-axioms.md)
- [Turaev–Viro–Barrett–Westbury state sum](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-barrett-westbury-state-sum.md)
- [Equivalence of Turaev–Viro and Reshetikhin–Turaev TQFTs of the Drinfeld center](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-equals-reshetikhin-turaev-of-center.md)
- [Semisimple module category over a fusion category](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md)
- [Lagrangian algebras in modular tensor categories](../module-categories-and-morita-equivalence/lagrangian-algebras-in-modular-tensor-categories.md)
- [Anomalies of fusion-category symmetries and fiber-functor obstruction](anomalies-and-fiber-functor-obstruction.md)
- [Symmetry TFT (SymTFT) sandwich construction](symmetry-tft-sandwich-construction.md)
- [Gapped boundary conditions of the SymTFT via Lagrangian algebras](symtft-gapped-boundaries-and-lagrangian-algebras.md)

## Proof depends on

- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Atiyah–Segal axioms for topological quantum field theories](../state-sum-tqfts-and-higher-gauge-theory/atiyah-segal-tqft-axioms.md)
- [Turaev–Viro–Barrett–Westbury state sum](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-barrett-westbury-state-sum.md)
- [Equivalence of Turaev–Viro and Reshetikhin–Turaev TQFTs of the Drinfeld center](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-equals-reshetikhin-turaev-of-center.md)
- [Semisimple module category over a fusion category](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md)
- [Lagrangian algebras in modular tensor categories](../module-categories-and-morita-equivalence/lagrangian-algebras-in-modular-tensor-categories.md)
- [Anomalies of fusion-category symmetries and fiber-functor obstruction](anomalies-and-fiber-functor-obstruction.md)
- [Symmetry TFT (SymTFT) sandwich construction](symmetry-tft-sandwich-construction.md)
- [Gapped boundary conditions of the SymTFT via Lagrangian algebras](symtft-gapped-boundaries-and-lagrangian-algebras.md)

## Sources

- [R. Thorngren, Y. Wang, *Fusion category symmetry. Part I. Anomaly in-flow and gapped phases*, JHEP 04 (2024), 132, Sections 2.3 and 2.4, Theorem 3](https://doi.org/10.1007/jhep04(2024)132)
- [L. Bhardwaj, L. E. Bottini, D. Pajer, S. Schäfer-Nameki, *Categorical Landau paradigm for gapped phases*, Phys. Rev. Lett. 133 (2024), 161601, Sections II and III](https://doi.org/10.1103/physrevlett.133.161601)
