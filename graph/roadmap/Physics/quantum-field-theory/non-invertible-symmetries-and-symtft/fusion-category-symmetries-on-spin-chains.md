# Anyonic spin chains and matrix product operator symmetry algebras

For a unitary fusion category $\mathcal{C}$, anyonic chains realize an exact $\mathcal{C}$-symmetry via commuting loop operators $Y_a$, while matrix product operator (MPO) algebras in PEPS and string-net models realize $\mathcal{C}$- and dual-category $\mathcal{C}^*_{\mathcal{M}}$-symmetries via the zipper identity.

Let $\mathcal{C}$ be a unitary [fusion category](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md) over $\mathbb{C}$ with [fusion rules](../fusion-and-modular-tensor-categories/fusion-ring-and-fusion-rules.md) $N_{ab}^c$ and unitary [$F$-symbols](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md), and let $L \ge 2$ be the number of sites on a periodic ring.

1. **Anyonic (RSOS) chain (Buican–Gromov, Section 2):** Fix a generating object $\rho \in \mathcal{C}$. The finite-dimensional **anyonic-chain Hilbert space** $\mathcal{H}_L(\mathcal{C}, \rho)$ is the direct sum over periodic sequences $(x_1, \dots, x_L) \in \mathrm{Irr}(\mathcal{C})^L$ ($x_{L+1} = x_1$) of $\bigotimes_{j=1}^L \operatorname{Hom}_{\mathcal{C}}(x_{j+1}, \rho \otimes x_j)$. For each simple channel $c \in \mathrm{Irr}(\mathcal{C})$, the local three-site projector $P_j^{(c)}$ acts on sites $(j-1, j, j+1)$ by recoupling $\rho \otimes \rho \to c$ via the $F$-symbols of $\mathcal{C}$, defining the local Hamiltonian $H = \sum_{j=1}^L \sum_c J_c P_j^{(c)}$ ($J_c \in \mathbb{R}$). For every simple object $a \in \mathrm{Irr}(\mathcal{C})$, fusing a closed $a$-loop around the ring defines a linear operator $Y_a \in \operatorname{End}(\mathcal{H}_L(\mathcal{C}, \rho))$ commuting with every $P_j^{(c)}$ and obeying the fusion ring of $\mathcal{C}$:

$$
[Y_a, P_j^{(c)}] = 0, \qquad Y_a Y_b = \sum_{c \in \mathrm{Irr}(\mathcal{C})} N_{ab}^c \, Y_c.
$$

2. **Matrix product operator (MPO) symmetry algebras in PEPS and string nets (Bultinck et al., Section 2; Lootens et al., Sections 2 and 3):** In tensor-network (PEPS) and string-net representations, translation-invariant MPOs

$$
O_a = \operatorname{Tr}_{\mathrm{virt}}\!\left(A_a^{[1]} A_a^{[2]} \cdots A_a^{[L]}\right)
$$

obey the local **zipper (pulling-through) identity** determined by the pentagon equation, closing under the fusion algebra $O_a O_b = \sum_c N_{ab}^c O_c$ (and on string-net domain walls determined by an indecomposable unitary left [$\mathcal{C}$-module category](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md) $\mathcal{M}$, realizing the [dual fusion category](../module-categories-and-morita-equivalence/dual-fusion-category.md) $\mathcal{C}^*_{\mathcal{M}}$).

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Fusion ring and fusion rules of a fusion category](../fusion-and-modular-tensor-categories/fusion-ring-and-fusion-rules.md)
- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Semisimple module category over a fusion category](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md)
- [Dual fusion category of a module category](../module-categories-and-morita-equivalence/dual-fusion-category.md)
- [Topological defect lines and fusion-category symmetries in 1+1D](fusion-category-symmetries-in-two-dimensions.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Fusion ring and fusion rules of a fusion category](../fusion-and-modular-tensor-categories/fusion-ring-and-fusion-rules.md)
- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Semisimple module category over a fusion category](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md)
- [Dual fusion category of a module category](../module-categories-and-morita-equivalence/dual-fusion-category.md)
- [Topological defect lines and fusion-category symmetries in 1+1D](fusion-category-symmetries-in-two-dimensions.md)

## Sources

- [M. Buican, A. Gromov, *Anyonic chains, topological defects, and conformal field theory*, Commun. Math. Phys. 356 (2017), 1017–1056, Section 2](https://doi.org/10.1007/s00220-017-2995-6)
- [N. Bultinck, M. Mariën, D. J. Williamson, M. B. Şahinoğlu, J. Haegeman, F. Verstraete, *Anyons and matrix product operator algebras*, Ann. Physics 378 (2017), 183–233, Section 2](https://doi.org/10.1016/j.aop.2017.01.004)
- [L. Lootens, J. Fuchs, J. Haegeman, C. Schweigert, F. Verstraete, *Matrix product operator symmetries and intertwiners in string-nets with domain walls*, SciPost Phys. 10 (2021), 053, Sections 2 and 3](https://doi.org/10.21468/scipostphys.10.3.053)
