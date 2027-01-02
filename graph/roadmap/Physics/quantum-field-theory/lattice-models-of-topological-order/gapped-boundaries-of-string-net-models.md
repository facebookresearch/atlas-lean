# Gapped boundaries of Kitaev and Levin–Wen models via module categories

Every indecomposable unitary module category $\mathcal{M}$ over a unitary fusion category $\mathcal{C}$ defines a commuting-projector gapped boundary Hamiltonian for the Levin–Wen string-net model whose category of boundary excitations is equivalent to the dual fusion category $\mathcal{C}^*_{\mathcal{M}}$.

Let $\mathcal{C}$ be a unitary fusion category over $\mathbb{C}$ and let $\mathcal{M}$ be an indecomposable unitary finite semisimple left [$\mathcal{C}$-module category](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md) with simple objects $\mathrm{Irr}(\mathcal{M})$ and unitary module associator $F$-symbols ${}^{\mathcal{M}} F$ solving the module pentagon equation. Let $\Gamma$ be the trivalent edge graph of a finite cellulation of a compact oriented surface $\Sigma$ with nonempty boundary $\partial \Sigma$, such that $\partial \Sigma$ is a union of edges and every vertex on $\partial \Sigma$ has two boundary edges and one bulk leg. (A trivalent graph drawn inside a disk, away from its boundary, gives no boundary data.) Bulk edges carry labels in $\mathrm{Irr}(\mathcal{C})$, boundary edges carry labels in $\mathrm{Irr}(\mathcal{M})$, and each vertex carries the corresponding multiplicity space.

**Theorem (Kitaev–Kong boundary construction and excitation category).**

1. **Commuting boundary projectors:** At each boundary vertex $v \in \partial \Sigma$, with its two boundary edges and its bulk leg, the projector $Q_v^{\mathcal{M}}$ enforces the module action branching rule $X_a \triangleright M_i \supset M_j$; at each boundary half-plaquette $p$, the operator $B_p^{\mathcal{M}} = \mathcal{D}^{-2} \sum_{s \in \mathrm{Irr}(\mathcal{C})} d_s B_p^{\mathcal{M}, s}$ acts via the module $F$-symbols ${}^{\mathcal{M}} F$. Together with the bulk [Levin–Wen operators](levin-wen-commuting-projectors.md), all bulk and boundary projectors are Hermitian, orthogonal, and pairwise commuting, defining a frustration-free gapped boundary Hamiltonian $H_{\mathrm{LW}}^{\mathcal{M}}$.
2. **Boundary excitation category:** Elementary pointlike excitations confined to the boundary $\partial \Sigma$ form a unitary fusion category equivalent to the [dual fusion category](../module-categories-and-morita-equivalence/dual-fusion-category.md)

$$
\mathcal{C}^*_{\mathcal{M}} = \mathrm{Fun}_{\mathcal{C}}(\mathcal{M}, \mathcal{M})^{\mathrm{rev}},
$$

and bulk-to-boundary fusion is given by the central forgetful functor from the [Drinfeld center](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md) $\mathcal{Z}(\mathcal{C}) \to \mathcal{C}^*_{\mathcal{M}}$.
3. **Kitaev quantum double specialization:** For $\mathcal{C} = \mathrm{Vec}_G$, Beigi–Shor–Whalen construct a gapped boundary of the [Kitaev $D(G)$ model](kitaev-quantum-double-lattice-hamiltonian.md) for each subgroup $K \le G$ and $2$-cocycle $\varphi \in Z^2(K, U(1))$.

## Depends on

- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Levin–Wen string-net Hilbert space and Hamiltonian](levin-wen-string-net-hamiltonian.md)
- [Commuting-projector property of Levin–Wen string-net Hamiltonians](levin-wen-commuting-projectors.md)
- [String operators, Ocneanu tube algebra, and Drinfeld-center excitations](levin-wen-string-operators-and-tube-algebra.md)
- [Kitaev quantum double lattice Hamiltonian on triangulations](kitaev-quantum-double-lattice-hamiltonian.md)
- [Semisimple module category over a fusion category](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md)
- [Dual fusion category of a module category](../module-categories-and-morita-equivalence/dual-fusion-category.md)

## Proof depends on

- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Levin–Wen string-net Hilbert space and Hamiltonian](levin-wen-string-net-hamiltonian.md)
- [Commuting-projector property of Levin–Wen string-net Hamiltonians](levin-wen-commuting-projectors.md)
- [String operators, Ocneanu tube algebra, and Drinfeld-center excitations](levin-wen-string-operators-and-tube-algebra.md)
- [Kitaev quantum double lattice Hamiltonian on triangulations](kitaev-quantum-double-lattice-hamiltonian.md)
- [Semisimple module category over a fusion category](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md)
- [Dual fusion category of a module category](../module-categories-and-morita-equivalence/dual-fusion-category.md)

## Sources

- [A. Kitaev, L. Kong, *Models for gapped boundaries and domain walls*, Commun. Math. Phys. 313 (2012), 351–373, Sections 4 and 5](https://doi.org/10.1007/s00220-012-1500-5)
- [S. Beigi, P. W. Shor, D. Whalen, *The quantum double model with boundary: condensations and symmetries*, Commun. Math. Phys. 306 (2011), 663–694, Sections 4 and 5](https://doi.org/10.1007/s00220-011-1294-x)
