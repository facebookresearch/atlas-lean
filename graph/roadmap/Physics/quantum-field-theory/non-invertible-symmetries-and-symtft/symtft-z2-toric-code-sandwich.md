# SymTFT sandwich for Z/2 symmetry and the toric code

For $\mathcal{C} = \mathrm{Vec}_{\mathbb{Z}/2}$, the 2+1D SymTFT is the $\mathbb{Z}/2$ toric code with anyons $\{1, e, m, f\}$ and exactly two Lagrangian algebras $L_e = 1 \oplus e$ and $L_m = 1 \oplus m$; their sandwich pairings produce the $2$-vacuum SSB phase and $1$-vacuum symmetric phase, while $L_e \leftrightarrow L_m$ implements Kramers–Wannier gauging.

Let $\mathcal{C} = \mathrm{Vec}_{\mathbb{Z}/2}$ be the untwisted [pointed fusion category](../module-categories-and-morita-equivalence/pointed-fusion-category-vec-g-omega.md) for $G = \mathbb{Z}/2$. Its [Drinfeld center](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md) $\mathcal{Z}(\mathrm{Vec}_{\mathbb{Z}/2}) \simeq \mathrm{Rep}(D(\mathbb{Z}/2))$ (the [Kitaev quantum double](../lattice-models-of-topological-order/kitaev-quantum-double-hopf-algebra.md) / [toric code](../../../QuantumInformation/quantum-error-correction/topological-codes/toric-code.md) modular tensor category) has $4$ simple anyons $\{1, e, m, f\}$ with abelian fusion $\mathbb{Z}/2 \times \mathbb{Z}/2$ ($e^2 = m^2 = f^2 = 1$, $e \otimes m = f$), quantum dimensions $d_1 = d_e = d_m = d_f = 1$, total quantum dimension $\mathcal{D} = 2$, and twists $\theta_1 = \theta_e = \theta_m = 1$, $\theta_f = -1$.

**Theorem (Complete SymTFT classification for $\mathbb{Z}/2$ symmetry).**

1. **Lagrangian algebras:** A [Lagrangian algebra](../module-categories-and-morita-equivalence/lagrangian-algebras-in-modular-tensor-categories.md) $L \in \mathcal{Z}(\mathrm{Vec}_{\mathbb{Z}/2})$ must satisfy $n_1(L) = 1$, $\operatorname{FPdim}(L) = \mathcal{D} = 2$, and contain only bosons ($\theta_a = 1$, excluding the fermion $f$). Since every simple object has $d_a = 1$, $L$ must be the direct sum of $1$ with a single nontrivial boson $a \in \{e, m\}$, yielding exactly two Lagrangian algebras (matching [Ostrik's classification](../module-categories-and-morita-equivalence/ostrik-classification-of-vec-g-omega-modules.md) of subgroups $H \in \{\{1\}, \mathbb{Z}/2\}$):

$$
L_e = 1 \oplus e \quad (\text{Dirichlet / electric, } \mathcal{M}_e = \mathrm{Vec}_{\mathbb{Z}/2}), \qquad L_m = 1 \oplus m \quad (\text{Neumann / magnetic, } \mathcal{M}_m = \mathrm{Vec}).
$$

2. **Two gapped phases and degeneracies:** Fixing the symmetry boundary $\mathfrak{B}_{\mathrm{sym}} = \mathfrak{B}_{L_e}$ (so the uncondensed line $m$ generates the $\mathbb{Z}/2$ boundary symmetry), the [gapped-phase classification](classification-of-1plus1d-symmetric-gapped-phases.md) yields exactly two indecomposable phases:
   - $\mathfrak{B}_{\mathrm{phys}} = \mathfrak{B}_{L_e}$: ground-state degeneracy $\langle L_e, L_e \rangle = 1^2 + 1^2 = 2$, with local order parameter $e$ charged under $m$ (the $\mathbb{Z}/2$ spontaneously broken phase);
   - $\mathfrak{B}_{\mathrm{phys}} = \mathfrak{B}_{L_m}$: ground-state degeneracy $\langle L_e, L_m \rangle = 1 \cdot 1 = 1$, with no nontrivial order parameter (the $\mathbb{Z}/2$-symmetric trivial phase).
3. **Kramers–Wannier gauging via $e \leftrightarrow m$ duality:** Exchanging $\mathfrak{B}_{\mathrm{sym}}$ from $L_e$ to $L_m$ implements [$\mathbb{Z}/2$ gauging](dual-symmetry-category-under-gauging.md) ($\mathrm{Vec}_{\mathbb{Z}/2} \to \mathrm{Rep}(\mathbb{Z}/2) \simeq \mathrm{Vec}_{\mathbb{Z}/2}$), swapping the SSB and symmetric phases; inserting the invertible $e \leftrightarrow m$ bulk domain wall inside the slab yields a duality interface between $\mathcal{T}$ and $\mathcal{T}/(\mathbb{Z}/2)$ upon compactification, which becomes a [Kramers–Wannier non-invertible Ising defect](kramers-wannier-non-invertible-ising-defect.md) inside $\mathcal{T}$ when $\mathcal{T}$ is self-dual under $\mathbb{Z}/2$ gauging.

## Depends on

- [Toric code](../../../QuantumInformation/quantum-error-correction/topological-codes/toric-code.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Pointed fusion category Vec_G^omega from a 3-cocycle](../module-categories-and-morita-equivalence/pointed-fusion-category-vec-g-omega.md)
- [Kitaev quantum double algebra D(G) and equivalence with Z(Vec_G)](../lattice-models-of-topological-order/kitaev-quantum-double-hopf-algebra.md)
- [Ostrik's classification of module categories over Vec_G^omega](../module-categories-and-morita-equivalence/ostrik-classification-of-vec-g-omega-modules.md)
- [Lagrangian algebras in modular tensor categories](../module-categories-and-morita-equivalence/lagrangian-algebras-in-modular-tensor-categories.md)
- [Dual symmetry category under generalized gauging](dual-symmetry-category-under-gauging.md)
- [Gapped boundary conditions of the SymTFT via Lagrangian algebras](symtft-gapped-boundaries-and-lagrangian-algebras.md)
- [Classification of 1+1D symmetric gapped phases via SymTFT and module categories](classification-of-1plus1d-symmetric-gapped-phases.md)
- [Kramers–Wannier duality as a non-invertible Ising defect on the spin chain](kramers-wannier-non-invertible-ising-defect.md)

## Proof depends on

- [Toric code](../../../QuantumInformation/quantum-error-correction/topological-codes/toric-code.md)
- [The toric code encodes two qubits](../../../QuantumInformation/quantum-error-correction/topological-codes/toric-code-encodes-two-qubits.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Pointed fusion category Vec_G^omega from a 3-cocycle](../module-categories-and-morita-equivalence/pointed-fusion-category-vec-g-omega.md)
- [Kitaev quantum double algebra D(G) and equivalence with Z(Vec_G)](../lattice-models-of-topological-order/kitaev-quantum-double-hopf-algebra.md)
- [Ostrik's classification of module categories over Vec_G^omega](../module-categories-and-morita-equivalence/ostrik-classification-of-vec-g-omega-modules.md)
- [Lagrangian algebras in modular tensor categories](../module-categories-and-morita-equivalence/lagrangian-algebras-in-modular-tensor-categories.md)
- [Gapped boundary conditions of the SymTFT via Lagrangian algebras](symtft-gapped-boundaries-and-lagrangian-algebras.md)
- [Classification of 1+1D symmetric gapped phases via SymTFT and module categories](classification-of-1plus1d-symmetric-gapped-phases.md)
- [Dual symmetry category under generalized gauging](dual-symmetry-category-under-gauging.md)
- [Kramers–Wannier duality as a non-invertible Ising defect on the spin chain](kramers-wannier-non-invertible-ising-defect.md)

## Sources

- [J. Kaidi, K. Ohmori, Y. Zheng, *Symmetry TFTs for non-invertible defects*, Commun. Math. Phys. 404 (2023), 1021–1124, Sections 3.1, 3.3, and 3.4](https://doi.org/10.1007/s00220-023-04859-7)
- [L. Bhardwaj, L. E. Bottini, D. Pajer, S. Schäfer-Nameki, *Categorical Landau paradigm for gapped phases*, Phys. Rev. Lett. 133 (2024), 161601, Section II](https://doi.org/10.1103/physrevlett.133.161601)
