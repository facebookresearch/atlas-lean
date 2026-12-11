# String operators, Ocneanu tube algebra, and Drinfeld-center excitations

Elementary anyonic excitations of the Levin–Wen string-net model are classified by irreducible representations of Ocneanu's tube algebra $\mathrm{Tube}(\mathcal{C})$, whose representation category is equivalent to the Drinfeld center $\mathcal{Z}(\mathcal{C})$, and are created in pairs by string operators determined by half-braidings, which on the ground space depend on their framed path only up to isotopy fixing the endpoints.

Let $\mathcal{C}$ be a unitary fusion category over $\mathbb{C}$ and consider the [Levin–Wen string-net Hamiltonian](levin-wen-string-net-hamiltonian.md) $H_{\mathrm{LW}}$ on a trivalent graph $\Gamma$ embedded in an oriented surface $\Sigma$. **Ocneanu's tube algebra** $\mathrm{Tube}(\mathcal{C})$ is the finite-dimensional associative $C^*$-algebra

$$
\mathrm{Tube}(\mathcal{C}) = \bigoplus_{a, b, c \in \mathrm{Irr}(\mathcal{C})} \operatorname{Hom}_{\mathcal{C}}(X_a \otimes X_b, X_b \otimes X_c),
$$

whose multiplication stacks string-net cylinders $S^1 \times [0,1]$ (with one marked boundary leg on each circle) and resolves the resulting diagram using the $F$-symbols of $\mathcal{C}$.

**Theorem (Tube-algebra equivalence and string-operator classification).**

1. **Equivalence with the Drinfeld center:** $\mathrm{Tube}(\mathcal{C})$ is a finite-dimensional semisimple algebra over $\mathbb{C}$, and its category of finite-dimensional representations is canonically equivalent as a linear category (and, with tensor structure transported from the center, as a [modular tensor category](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)) to the [Drinfeld center](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md):

$$
\mathrm{Rep}(\mathrm{Tube}(\mathcal{C})) \simeq \mathcal{Z}(\mathcal{C}).
$$

2. **Pointlike excitations:** The local excitation Hilbert space supported on a punctured disk around a single violated plaquette (or vertex-plaquette site) carries a canonical $\mathrm{Tube}(\mathcal{C})$-module structure, so elementary anyonic superselection sectors of $H_{\mathrm{LW}}$ are labeled by $\mathrm{Irr}(\mathcal{Z}(\mathcal{C}))$.
3. **String operators up to isotopy of the path:** For a simple charge $(Z, \gamma_Z) \in \mathrm{Irr}(\mathcal{Z}(\mathcal{C}))$, take endpoint spaces on two punctured disks carrying the corresponding irreducible tube module and its dual. The charge determines a string operator $W_{(Z, \gamma_Z)}(\gamma)$ along any open path $\gamma$ on the dual lattice, built locally from the half-braiding tensors $\gamma_Z$ (solving the Levin–Wen half-braiding equations), which commutes with every $Q_v$ and $B_p$ away from the endpoints of $\gamma$, is unchanged on $\mathcal{H}_{\mathrm{gs}}$ under isotopies of the framed path that fix the endpoints and their framing (paths that wind differently around a handle can act differently), and maps the ground space to the sector with these two endpoint charges. For a non-vacuum simple charge this creates a particle-antiparticle pair.

## Depends on

- [Levin–Wen string-net Hilbert space and Hamiltonian](levin-wen-string-net-hamiltonian.md)
- [Commuting-projector property of Levin–Wen string-net Hamiltonians](levin-wen-commuting-projectors.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Non-degenerate braiding and modular tensor categories](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)

## Proof depends on

- [Levin–Wen string-net Hilbert space and Hamiltonian](levin-wen-string-net-hamiltonian.md)
- [Commuting-projector property of Levin–Wen string-net Hamiltonians](levin-wen-commuting-projectors.md)
- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Non-degenerate braiding and modular tensor categories](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)

## Sources

- [M. Müger, *From subfactors to categories and topology II: The quantum double of tensor categories and subfactors*, J. Pure Appl. Algebra 180 (2003), 159–219, Section 5.1](https://doi.org/10.1016/s0022-4049(02)00248-7)
- [M. A. Levin, X.-G. Wen, *String-net condensation: A physical mechanism for topological phases*, Phys. Rev. B 71 (2005), 045110, Section IV](https://doi.org/10.1103/physrevb.71.045110)
- [T. Lan, X.-G. Wen, *Topological quasiparticles and the holographic bulk-edge relation in (2+1)-dimensional string-net models*, Phys. Rev. B 90 (2014), 115119, Sections II and III](https://doi.org/10.1103/PhysRevB.90.115119)
- [Y. Hu, N. Geer, Y.-S. Wu, *Full dyon excitation spectrum in extended Levin–Wen models*, Phys. Rev. B 97 (2018), 195154, Sections III and V](https://doi.org/10.1103/physrevb.97.195154)
- [C.-H. Lin, M. Levin, F. J. Burnell, *Generalized string-net models: A thorough exposition*, Phys. Rev. B 103 (2021), 195155, Section IV](https://doi.org/10.1103/physrevb.103.195155)
